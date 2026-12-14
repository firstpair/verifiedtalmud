import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:7–8. Code 1 stands for forbidding her to the paramour as to the husband, code 2 for forfeiting her marriage contract. Rav Yehuda of Diskarta gives the first purpose. The court warns a woman whose husband cannot, only to disqualify her from her marriage contract; Rav Ḥanina of Sura infers the second purpose, which differs from Rav Yehuda’s. -/
namespace Talmud.BetrothedWarningPurposes
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יהודה", "מדיסקרתא", "לא", "לאוסרה", "לבועל", "כבעל", "דתנן", "כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל"]
def paragraph8 : List String := ["א\"ר", "חנינא", "מסורא", "ת\"ש", "ואלו", "שבית", "דין", "מקנין", "להן", "מי", "שנתחרש", "בעלה", "או", "נשתטה", "או", "שהיה", "חבוש", "בבית", "האסורין", "ולא", "להשקותה", "אמרו", "אלא", "לפוסלה", "מכתובתה", "ש\"מ", "בעי", "התראה", "ש\"מ"]

def words : List String := paragraph7 ++ paragraph8
abbrev warningAim (p : Person) : Nat := if p = «rav-yehudah-of-diskarta» then 1 else if p = «rav-hanina-from-sura» then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-of-diskarta» then decide ((words.drop 1).take 3 = ["רב", "יהודה", "מדיסקרתא"]) else
  if p = «rav-hanina-from-sura» then decide ((words.drop 16).take 2 = ["חנינא", "מסורא"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 4).take 4 = ["לא", "לאוסרה", "לבועל", "כבעל"]) ∧
    (warningAim «rav-yehudah-of-diskarta» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-of-diskarta» = true ∧
     inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 37).take 3 = ["אלא", "לפוסלה", "מכתובתה"]) ∧
    (warningAim «rav-hanina-from-sura» = 2 ∧ warningAim «rav-yehudah-of-diskarta» ≠ warningAim «rav-hanina-from-sura») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothedWarningPurposes
