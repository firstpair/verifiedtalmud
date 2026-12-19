import VerifiedTalmud.Catalog
/-! 15b:18. Seven days after separation. His seven days of counting. -/
namespace Talmud.PriestImpuritySevenDays
open Catalog

def words : List String := ["מצורע", "מהו", "שישלח", "קרבנותיו", "ת\"ש", "דתניא", "(יחזקאל", "מד,", "כו)", "ואחרי", "טהרתו", "אחר", "פרישתו", "מן", "המת", "שבעת", "ימים", "יספרו", "לו", "אלו", "ז'", "ימי", "ספירו", "(יחזקאל", "מד,", "כז)", "וביום", "באו", "אל", "הקודש", "אל", "החצר", "הפנימית", "לשרת", "בקודש", "יקריב", "חטאתו"]

abbrev countingDays4454 : Nat := 7

theorem textualCase  :
    ((words.drop 15).take 4 = ["שבעת", "ימים", "יספרו", "לו"]) ∧
    (countingDays4454 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 4 = ["אלו", "ז'", "ימי", "ספירו"]) ∧
    (countingDays4454 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriestImpuritySevenDays
