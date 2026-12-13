import VerifiedTalmud.Catalog

namespace Talmud.StewardOath
open Catalog
set_option autoImplicit false

/-! DISPUTE oaths upon returning property. The baraita's broad
position is kept distinct from Shmuel's reported ruling. -/
inductive View where | first | named (p : Person) | both
def oath : View → Prop → Prop
  | .first, court => ¬court
  | .named p, court => p = «abba-shaul» ∧ court
  | .both, _ => True

theorem reverse (court : Prop) :
    oath (.named «abba-shaul») court ↔ ¬oath .first court := by simp [oath]

theorem agreement (court : Prop) :
    (oath (.named «abba-shaul») court ↔ oath .both court) ↔ court := by
  simp [oath]

theorem no_single_test (court : Prop) :
    (oath (.named «abba-shaul») court ↔ oath .both court) ∨
    (oath .first court ↔ oath .both court) := by
  simp [oath]
  <;> exact Classical.em court

theorem identify (v : View)
    (k : v = .first ∨ v = .named «abba-shaul» ∨ v = .both) :
    (oath v True ∧ ¬oath v False) ↔ v = .named «abba-shaul» := by
  rcases k with rfl|rfl|rfl <;> simp [oath]

/-! SOURCE Rav Tahlifa's wording and Rabbi Abbahu's correction.
MODEL literal payment entails treatment as a paid guardian but
the converse is left open. -/
def rationale (p : Person) (paid analogous : Prop) :=
  (p = «rebbi-tahlifa» ∧ paid) ∨ (p = «rabbi-abahu» ∧ analogous)

theorem one_way (paid likePaid : Prop) (h : paid → likePaid)
    (k : rationale «rebbi-tahlifa» paid likePaid) :
    rationale «rabbi-abahu» paid likePaid := by
  have : «rebbi-tahlifa» ≠ «rabbi-abahu» := by decide
  unfold rationale at *
  grind

theorem correction (paid likePaid : Prop) :
    (rationale «rabbi-abahu» paid likePaid ∧ ¬rationale «rebbi-tahlifa» paid likePaid) ↔
    likePaid ∧ ¬paid := by
  have : «rebbi-tahlifa» ≠ «rabbi-abahu» := by decide
  unfold rationale
  grind

end Talmud.StewardOath
