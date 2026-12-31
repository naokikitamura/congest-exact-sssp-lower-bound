import Reach250.GadgetCore

/-! All vertices of the public network, including the central paths,
branches and padding leaves. Each spoke includes its relay at depth 0.
The common centre is not counted in any spoke. -/
namespace Reach250.Gadget

def size (L : Nat) : Nat := 16*L^2

def coreSize (N L r : Nat) : Nat := 2*N*(L*r+1)+(r+1)*L+4*L+1

abbrev Vertex (N L r : Nat) :=
  Track N (L*r) ⊕ ((Fin (r+1) × Fin L) ⊕ ((Bool × Fin (2*L)) ⊕
    (Unit ⊕ Fin (size L-coreSize N L r))))

variable {N L r : Nat}

def onTrack (x : Track N (L*r)) : Vertex N L r := .inl x
def spoke (i : Fin (r+1)) (d : Fin L) : Vertex N L r := .inr (.inl (i,d))
def branch (b : Bool) (d : Fin (2*L)) : Vertex N L r := .inr (.inr (.inl (b,d)))
def centre : Vertex N L r := .inr (.inr (.inr (.inl ())))
def leaf (i : Fin (size L-coreSize N L r)) : Vertex N L r :=
  .inr (.inr (.inr (.inr i)))

theorem coreSize_le {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hL : L = N*r) : coreSize N L r ≤ size L := by
  have hNL : N ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_right N hr
  have hrL : r ≤ L := by rw [hL]; exact Nat.le_mul_of_pos_left r hN
  have hp : 1 ≤ L := hN.trans hNL
  have hNH : N*(L*r) = L*L := by calc
    N*(L*r) = (N*r)*L := by ring
    _ = L*L := by rw [← hL]
  have hrmul := Nat.mul_le_mul_right L hrL
  have hLmul : L ≤ L*L := by simpa using Nat.mul_le_mul_right L hp
  unfold coreSize size
  rw [pow_two, Nat.mul_assoc, Nat.mul_add, Nat.mul_one, hNH, Nat.mul_add, Nat.add_mul, one_mul]
  omega

theorem trackBudget {N L r : Nat} (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hL : L = N*r) : N*(L*r+1) ≤ size L := by
  have hc := coreSize_le hN hr hL
  unfold coreSize at hc
  have h : N*(L*r+1) ≤ 2*N*(L*r+1) := by rw [Nat.mul_assoc]; omega
  omega

theorem vertex_card (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) :
    Fintype.card (Vertex N L r) = size L := by
  have hc := coreSize_le hN hr hL
  have he : Fintype.card (Vertex N L r) =
      coreSize N L r + (size L-coreSize N L r) := by
    simp only [Vertex, Track, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_unit]
    unfold coreSize
    ring
  rw [he, Nat.add_sub_of_le hc]

noncomputable def vertexLabel (hN : 1 ≤ N) (hr : 1 ≤ r) (hL : L = N*r) :
    Vertex N L r ≃ Fin (size L) :=
  Fintype.equivFinOfCardEq (vertex_card hN hr hL)

/-- The auxiliary vertices never appear on a tight step of positive length. -/
def heightPhi (ell : Fin N → Fin N) : Vertex N L r → Nat
  | .inl x => phi ell x
  | .inr _ => 0

theorem heightPhi_bound (ell : Fin N → Fin N) (hN : 1 ≤ N) (hr : 1 ≤ r)
    (hL : L = N*r) (x : Vertex N L r) : heightPhi ell x < size L := by
  rcases x with x|x
  · exact phi_lt_budget ell x (trackBudget hN hr hL)
  · change 0 < size L
    unfold size
    have hpos : 0 < L := by rw [hL]; exact Nat.mul_pos hN hr
    positivity

end Reach250.Gadget
