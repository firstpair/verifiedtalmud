import VerifiedTalmud.Catalog
/-! 74b:4. The flags mark that the act incurs karet in another setting and that one sits in the sun or cold to suffer. Just as labor is something that incurs karet elsewhere, the affliction is defined by the first flag alone, so mere suffering adds nothing. The baraita names piggul and notar, one each: two examples. -/
namespace Talmud.AfflictionThatIncursKaret
open Catalog

def words : List String := ["תניא", "אידך", "תענו", "את", "נפשותיכם", "יכול", "ישב", "בחמה", "ובצנה", "ויצטער", "ת\"ל", "וכל", "מלאכה", "לא", "תעשו", "מה", "מלאכה", "דבר", "שחייבין", "עליו", "במקום", "אחר", "אף", "ענוי", "נפש", "שחייבין", "עליו", "במקום", "אחר", "ואי", "זה", "זה", "זה", "פגול", "ונותר"]

abbrev afflictionCounts (karetElsewhere sitsInSun : Bool) : Bool := karetElsewhere
abbrev karetExamples (piggul notar : Nat) : Nat := piggul + notar

theorem textualCase (k s : Bool) :
    ((words.drop 15).take 7 = ["מה", "מלאכה", "דבר", "שחייבין", "עליו", "במקום", "אחר"]) ∧
    (afflictionCounts k s = afflictionCounts k false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence (a b : Nat) :
    ((words.drop 32).take 3 = ["זה", "פגול", "ונותר"]) ∧
    (a = 1 → b = 1 → karetExamples a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold karetExamples
  omega

end Talmud.AfflictionThatIncursKaret
