import VerifiedTalmud.Catalog
/-! 20a:13. Count one for each of the four conditions named by Rabbi Yoḥanan ben Dahavai. Number the four conditions from zero in the order of the text. -/
namespace Talmud.FourAngelicReports
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "בן", "דהבאי", "ארבעה", "דברים", "סחו", "לי", "מלאכי", "השרת", "חיגרין", "מפני", "מה", "הויין", "מפני", "שהופכים", "את", "שולחנם", "אילמים", "מפני", "מה", "הויין", "מפני", "שמנשקים", "על", "אותו", "מקום", "חרשים", "מפני", "מה", "הויין", "מפני", "שמספרים", "בשעת", "תשמיש", "סומין", "מפני", "מה", "הויין", "מפני", "שמסתכלים", "באותו", "מקום"]

def inPassage (p : Person) : Bool :=
  if p = «yohanan-b-dahavai» then decide ((words.drop 2).take 3 = ["יוחנן", "בן", "דהבאי"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «yohanan-b-dahavai» = true ∧
     (words.drop 5).take 6 = ["ארבעה", "דברים", "סחו", "לי", "מלאכי", "השרת"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (i : Nat) :
    (inPassage «yohanan-b-dahavai» = true ∧
     (words.drop 11).take 1 = ["חיגרין"] ∧
     (words.drop 19).take 1 = ["אילמים"] ∧
     (words.drop 28).take 1 = ["חרשים"] ∧
     (words.drop 36).take 1 = ["סומין"]) ∧
    (i < 4 → i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourAngelicReports
