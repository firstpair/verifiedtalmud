import VerifiedTalmud.Catalog
/-! 2:5. Exclusion from this particular ruling leaves the eventual damages for a fall open. -/
namespace Talmud.RoofReading
open Catalog

def wording : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "שֶׁקָּפְצוּ.", "נָפְלוּ", "לֹא", "בְדָא."]

def assessed (p : Person) (jumped : Bool) (loss : Nat) : Option Nat :=
  if p = «rabbi-yochanan-b-napacha» ∧ jumped then some loss else none
theorem recover (j : Bool) (a b : Nat) :
    assessed «rabbi-yochanan-b-napacha» j a = some b ↔ j = true ∧ a = b := by cases j <;> simp [assessed]
theorem openFall (loss : Nat) : assessed «rabbi-yochanan-b-napacha» false loss ≠ some 0 ∧
    assessed «rabbi-yochanan-b-napacha» false loss ≠ assessed «rabbi-yochanan-b-napacha» true loss := by simp [assessed]
theorem finalContrast : wording.drop 5 = ["שֶׁקָּפְצוּ.","נָפְלוּ","לֹא","בְדָא."] ∧
    assessed «rabbi-yochanan-b-napacha» true 1 ≠ assessed «rabbi-yochanan-b-napacha» false 1 := by decide

end Talmud.RoofReading
