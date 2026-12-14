import VerifiedTalmud.Catalog
/-! 56b:7–8. The number is the years about which both witnesses testify. Both speak of the same three years, so Rav Yehuda holds that the difference in crops does not matter. When one witness testifies to the first, third and fifth years and the other to the second, fourth and sixth, no year has two witnesses. -/
namespace Talmud.WheatOrBarleyAndAlternateYears
open Catalog

def paragraph7 : List String := ["אמר", "רב", "יהודה", "אחד", "אומר", "אכלה", "חטים", "ואחד", "אומר", "אכלה", "שעורים", "הרי", "זו", "חזקה", "מתקיף", "לה", "רב", "נחמן", "אלא", "מעתה", "אחד", "אומר", "אכלה", "ראשונה", "שלישית", "וחמישית", "ואחד", "אומר", "אכלה", "שניה", "רביעית", "וששית", "הכי", "נמי", "דהויא", "חזקה"]
def paragraph8 : List String := ["א\"ל", "רב", "יהודה", "הכי", "השתא", "התם", "בשתא", "דקא", "מסהיד", "מר", "לא", "קא", "מסהיד", "מר", "הכא", "תרוייהו", "בחדא", "שתא", "קא", "מסהדי", "מאי", "איכא", "למימר", "בין", "חיטי", "לשערי", "לאו", "אדעתייהו", "דאינשי:"]

def words : List String := paragraph7 ++ paragraph8
abbrev chazaka (yearsWithTwoWitnesses : Nat) : Prop := 3 ≤ yearsWithTwoWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יהודה", "אחד"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 14).take 4 = ["מתקיף", "לה", "רב", "נחמן"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 9 = ["אכלה", "חטים", "ואחד", "אומר", "אכלה", "שעורים", "הרי", "זו", "חזקה"]) ∧
    (y = 3 → chazaka y) := by
  refine ⟨by decide, ?_⟩
  unfold chazaka
  omega

theorem consequence (y : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 9 = ["התם", "בשתא", "דקא", "מסהיד", "מר", "לא", "קא", "מסהיד", "מר"]) ∧
    (y = 0 → ¬ chazaka y) := by
  refine ⟨by decide, ?_⟩
  unfold chazaka
  omega

end Talmud.WheatOrBarleyAndAlternateYears
