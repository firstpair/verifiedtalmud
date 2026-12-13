import VerifiedTalmud.Catalog
/-! 44b:18–19. Both begin with the universal quantifier and use the same verb. The second puts the verb one position later and has a two-word object in place of the first saying’s single word. Pappa’s example ends the first paragraph. The neck gloss and Rava’s request occur only after the second formulation begins. This verifies the order of the attributions. -/
namespace Talmud.PappaAndAhaOnTwoSayingsAboutLife
open Catalog

def paragraph18 : List String := ["כל", "נפש", "משיב", "נפש", "אמר", "רב", "פפא", "אפילו", "גילדני", "דבי", "גילי"]
def paragraph19 : List String := ["כל", "הקרוב", "לנפש", "משיב", "את", "הנפש", "אמר", "רב", "אחא", "בר", "יעקב", "עונקא", "א\"ל", "רבא", "לשמעיה", "כי", "מייתית", "לי", "אומצא", "דבישרא", "טרח", "ואייתי", "לי", "מהיכא", "דמקרב", "לבי", "ברוך"]

def words : List String := paragraph18 ++ paragraph19
def opening := paragraph18.take 4
def secondLine := paragraph19.take 6

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 18).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["כל", "נפש", "משיב", "נפש"] ∧
     (words.drop 11).take 6 = ["כל", "הקרוב", "לנפש", "משיב", "את", "הנפש"]) ∧
    (opening.head? = secondLine.head? ∧ opening[2]? = secondLine[3]? ∧ opening[2]? ≠ secondLine[2]? ∧ (opening.drop 3).length = 1 ∧ (secondLine.drop 4).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 4 = ["אפילו", "גילדני", "דבי", "גילי"] ∧
     (words.drop 22).take 1 = ["עונקא"] ∧
     (words.drop 34).take 4 = ["מהיכא", "דמקרב", "לבי", "ברוך"]) ∧
    (7 + 4 = paragraph18.length ∧ paragraph18.length + 6 = 17 ∧ 22 < 24) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaAndAhaOnTwoSayingsAboutLife
