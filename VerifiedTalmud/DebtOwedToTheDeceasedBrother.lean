import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 81b:9–11. The flags say the baraita is authoritative and that the levir owed the deceased brother. The debt is taken from the levir, land is bought with it, and he eats the produce; Abaye suggests this was done for his benefit. Rav Minyumi son of Rav Naḥumi reports, from Rav Yosef bar Minyumi, that Rav Naḥman said it is not an authoritative teaching, so the debt is not taken from the levir on its strength. -/
namespace Talmud.DebtOwedToTheDeceasedBrother
open Catalog

def paragraph9 : List String := ["נפק", "רב", "יוסף", "דק", "ואשכח", "דתניא", "הרי", "שהיה", "נושה", "באחיו", "ומת", "והניח", "שומרת", "יבם", "לא", "יאמר", "הואיל", "ושאני", "יורש", "החזקתי", "אלא", "מוציאין", "מיבם", "ויקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]
def paragraph10 : List String := ["א\"ל", "אביי", "דלמא", "דטבא", "ליה", "עבדו", "ליה", "א\"ל", "תנא", "תני", "מוציאין", "ואת", "אמרת", "דטבא", "ליה", "עבדו", "ליה"]
def paragraph11 : List String := ["הדור", "שלחוה", "קמיה", "דרב", "מניומי", "בריה", "דרב", "נחומי", "אמר", "להו", "הכי", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "זו", "אינה", "משנה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev yavamKeepsDebt (baraitaAuthoritative owedTheBrother : Bool) : Bool := !owedTheBrother || !baraitaAuthoritative

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["נפק", "רב", "יוסף", "דק"]) else
  if p = «abaye» then decide ((words.drop 29).take 3 = ["א\"ל", "אביי", "דלמא"]) else
  if p = «rav-minyomi-b-rav-nahumi» then decide ((words.drop 49).take 5 = ["דרב", "מניומי", "בריה", "דרב", "נחומי"]) else
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 58).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 62).take 4 = ["אמר", "רב", "נחמן", "זו"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-minyomi-b-rav-nahumi» = true ∧
     inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 21).take 8 = ["מוציאין", "מיבם", "ויקח", "בהן", "קרקע", "והוא", "אוכל", "פירות"]) ∧
    (yavamKeepsDebt true true = false ∧ yavamKeepsDebt true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-minyomi-b-rav-nahumi» = true ∧
     inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 62).take 6 = ["אמר", "רב", "נחמן", "זו", "אינה", "משנה"]) ∧
    (yavamKeepsDebt false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DebtOwedToTheDeceasedBrother
