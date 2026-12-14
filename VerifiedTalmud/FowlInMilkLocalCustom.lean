import VerifiedTalmud.Catalog
/-! 130a:10–11. The flag records that the species has mother’s milk. The dish was fowl in milk. Levi declined it but did not ban the townspeople, since they might follow this view. -/
namespace Talmud.FowlInMilkLocalCustom
open Catalog

def paragraph10 : List String := ["לוי", "איקלע", "לבי", "יוסף", "רישבא", "קריבו", "ליה", "רישא", "דטוותא", "בחלבא", "לא", "אכל", "כי", "אתא", "לקמיה", "דרבי", "א\"ל", "אמאי", "לא", "תשמתינהו", "א\"ל", "אתריה", "דר'", "יהודה", "בן", "בתירה", "הוה", "ואמינא", "דילמא", "דרש", "להו", "כר'", "יוסי", "הגלילי"]
def paragraph11 : List String := ["דתנן", "ר'", "יוסי", "הגלילי", "אומר", "נאמר", "(דברים", "יד,", "כא)", "לא", "תאכלו", "כל", "נבלה", "ונאמר", "(דברים", "יד,", "כא)", "לא", "תבשל", "גדי", "בחלב", "אמו", "את", "שאסור", "משום", "נבלה", "אסור", "לבשל", "בחלב", "עוף", "שאסור", "משום", "נבלה", "יכול", "יהא", "אסור", "לבשל", "בחלב", "ת\"ל", "בחלב", "אמו", "יצא", "עוף", "שאין", "לו", "חלב", "אם"]

def words : List String := paragraph10 ++ paragraph11
abbrev galileanForbids (hasMothersMilk : Bool) := hasMothersMilk

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 2 = ["לוי", "איקלע"]) else
  if p = «rabi» then decide ((words.drop 14).take 2 = ["לקמיה", "דרבי"]) else
  if p = «rabbi-yose-hagelili» then decide ((words.drop 32).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 75).take 6 = ["יצא", "עוף", "שאין", "לו", "חלב", "אם"]) ∧
    (galileanForbids m = false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 7).take 5 = ["רישא", "דטוותא", "בחלבא", "לא", "אכל"] ∧
     (words.drop 28).take 6 = ["דילמא", "דרש", "להו", "כר'", "יוסי", "הגלילי"]) ∧
    (galileanForbids false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FowlInMilkLocalCustom
