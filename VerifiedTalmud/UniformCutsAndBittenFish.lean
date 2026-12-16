import VerifiedTalmud.Catalog
/-! 23b:3. The local standard weight defeats this proposed mark. The cited baraita includes both cut pieces and a bitten fish. This comparison motivates the meat question. -/
namespace Talmud.UniformCutsAndBittenFish
open Catalog

def words : List String := ["וחתיכות", "של", "בשר", "וכו':", "אמאי", "להוי", "משקלא", "סימן", "במשקלא", "דשוין", "ותהוי", "חתיכה", "גופה", "סימן", "או", "דדפקא", "או", "דאטמא", "מי", "לא", "תניא", "מצא", "חתיכות", "דגים", "ודג", "נשוך", "חייב", "להכריז", "חביות", "של", "יין", "ושל", "שמן", "ושל", "תבואה", "ושל", "גרוגרות", "ושל", "זיתים", "הרי", "אלו", "שלו"]

abbrev singles507 (a b : Nat) := a ≠ b
abbrev announce507 (cut bitten : Bool) := cut || bitten

theorem textualCase (w : Nat) :
    ((words.drop 8).take 2 = ["במשקלא", "דשוין"]) ∧
    (¬ singles507 w w) := by
  refine ⟨by decide, ?_⟩
  unfold singles507
  omega

theorem consequence (c : Bool) :
    ((words.drop 21).take 7 = ["מצא", "חתיכות", "דגים", "ודג", "נשוך", "חייב", "להכריז"]) ∧
    (announce507 c (!c) = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UniformCutsAndBittenFish
