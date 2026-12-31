import Reach250.Projection

/-! The two tracks of every original vertex. The Boolean on a track
is its entrance side, not its direction of increasing column. -/
namespace Reach250.Gadget

abbrev Track (N H : Nat) := Fin N × Bool × Fin (H+1)

variable {N H : Nat}

def endCol (H : Nat) (side : Bool) : Fin (H+1) :=
  if side then Fin.last H else 0

def entry (v : Fin N) (side : Bool) : Track N H :=
  (v, side, endCol H side)

def exit (v : Fin N) (side : Bool) : Track N H :=
  (v, !side, endCol H side)

def phi (ell : Fin N → Fin N) (x : Track N H) : Nat :=
  (ell x.1).val * (H+1) + if x.2.1 then H-x.2.2.val else x.2.2.val

theorem endCol_false (H : Nat) : (endCol H false).val = 0 := rfl

theorem endCol_true (H : Nat) : (endCol H true).val = H := rfl

theorem phi_entry (ell : Fin N → Fin N) (v : Fin N) (side : Bool) :
    phi ell (entry (H := H) v side) = (ell v).val*(H+1) := by
  cases side <;> simp [phi, entry, endCol]

theorem phi_exit (ell : Fin N → Fin N) (v : Fin N) (side : Bool) :
    phi ell (exit (H := H) v side) = (ell v).val*(H+1)+H := by
  cases side <;> simp [phi, exit, endCol]

theorem phi_lt (ell : Fin N → Fin N) (x : Track N H) :
    phi ell x < N*(H+1) := by
  rcases x with ⟨v,a,j⟩
  have hv := Nat.mul_le_mul_right (H+1) (show (ell v).val+1 ≤ N from (ell v).isLt)
  rw [Nat.add_mul, one_mul] at hv
  have hj : j.val ≤ H := by omega
  cases a <;> simp [phi] <;> omega

theorem phi_lt_budget (ell : Fin N → Fin N) (x : Track N H)
    {n : Nat} (h : N*(H+1) ≤ n) : phi ell x < n :=
  (phi_lt ell x).trans_le h

theorem phi_step_false (ell : Fin N → Fin N) (v : Fin N) (j : Fin H) :
    phi ell (v,false,j.succ) = phi ell (v,false,j.castSucc) + 1 := by
  simp [phi]
  omega

theorem phi_step_true (ell : Fin N → Fin N) (v : Fin N) (j : Fin H) :
    phi ell (v,true,j.castSucc) = phi ell (v,true,j.succ) + 1 := by
  have hj := j.isLt
  simp [phi]
  omega

theorem phi_vertical (ell : Fin N → Fin N) (v : Fin N) (side : Bool) :
    phi ell (exit (H := H) v side) = phi ell (entry (H := H) v side)+H := by
  rw [phi_exit, phi_entry]

theorem phi_layer (ell : Fin N → Fin N) (u v : Fin N) (side : Bool)
    (h : (ell v).val = (ell u).val+1) :
    phi ell (entry (H := H) v side) = phi ell (exit (H := H) u side)+1 := by
  rw [phi_entry, phi_exit, h, Nat.add_mul, one_mul]
  omega

theorem entry_exit_ne (v : Fin N) (side : Bool) :
    entry (H := H) v side ≠ exit (H := H) v side := by
  cases side <;> simp [entry, exit]

theorem entry_vertex (v : Fin N) (side : Bool) :
    (entry (H := H) v side).1 = v := rfl

theorem exit_vertex (v : Fin N) (side : Bool) :
    (exit (H := H) v side).1 = v := rfl

theorem entry_col (v : Fin N) (side : Bool) :
    (entry (H := H) v side).2.2 = endCol H side := rfl

theorem exit_col (v : Fin N) (side : Bool) :
    (exit (H := H) v side).2.2 = endCol H side := rfl

end Reach250.Gadget
