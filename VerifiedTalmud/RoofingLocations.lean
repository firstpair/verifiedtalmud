import VerifiedTalmud.Catalog
/-! 17b:9. DISPUTE Nehardea version. Use six handbreadths to a cubit and the stated four-cubit measure. -/
namespace Talmud.RoofingLocations
open Catalog

def invalid (p : Person) (middle : Bool) (width : Nat) :=
  if p = «shmuel-(amora)» ∧ middle = true then 4 ≤ width else 4*6 ≤ width

theorem gap (m : Bool) (w : Nat) : (invalid «shmuel-(amora)» m w ∧ ¬invalid «rav» m w) ↔
    m = true ∧ 4 ≤ w ∧ w < 24 := by
  have e : «rav» ≠ «shmuel-(amora)» := by decide
  cases m <;> simp [invalid,e] <;> omega

theorem weaker (m : Bool) (w : Nat) (h : invalid «rav» m w) : invalid «shmuel-(amora)» m w := by
  have e : «rav» ≠ «shmuel-(amora)» := by decide
  cases m <;> simp [invalid,e] at * <;> omega

end Talmud.RoofingLocations
