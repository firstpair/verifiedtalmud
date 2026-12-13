import VerifiedTalmud.Catalog
/-! Shabbat 56b:16–18. SOURCE: Rabbi Shmuel bar Nahmani in
Rabbi Yonatan's name. MODEL: integer age in [8,18), sums paid from
Josiah's property. The upper endpoint is an explicit convention.
Reimbursement does not establish that a judgment was erroneous. -/
namespace Talmud.JosiahLedger
open Catalog

def years : List String := ["מבן", "שמנה", "עד", "שמנה", "עשרה"]
def payer : List String := ["שנתן", "להם", "משלו"]

abbrev Entry := Nat × Nat

def due (via teacher king : Person) (e : Entry) :=
  if via = «rabbi-shmuel-b-nahmani» ∧ teacher = «rabbi-yonatan» ∧ king = «josiah» ∧ 8 ≤ e.1 ∧ e.1 < 18 then e.2 else 0

def total (via teacher king : Person) (xs : List Entry) :=
  (xs.map (due via teacher king)).sum

theorem window (age amount : Nat) :
    0 < due «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (age,amount) ↔ 8≤age ∧ age<18 ∧ amount>0 := by
  simp [due]
  split <;> omega

theorem endpoints (v : Nat) :
    due «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (8,v) = v ∧ due «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (18,v) = 0 := by
  simp [due]

theorem merge (l r : List Entry) :
    total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (l++r) = total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» l + total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» r := by
  simp [total]

theorem insert (l r : List Entry) (a v : Nat) :
    total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (l++r) < total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (l++(a,v)::r) ↔
    8≤a ∧ a<18 ∧ v>0 := by
  rw [merge,merge,←window]
  simp [total]

theorem bound (xs : List Entry) :
    total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» xs ≤ (xs.map Prod.snd).sum := by
  induction xs with
  | nil => simp [total]
  | cons e es ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    unfold due
    split <;> omega

theorem own (xs : List Entry) (royal claimant : Nat)
    (h : royal + claimant = total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» xs) :
    claimant = 0 ↔ royal = total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» xs := by omega

theorem independent (xs : List Entry) (n : Nat) :
    total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» (xs++[(18,n)]) = total «rabbi-shmuel-b-nahmani» «rabbi-yonatan» «josiah» xs := by
  simp [total,due]

end Talmud.JosiahLedger
