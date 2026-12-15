import VerifiedTalmud.Catalog
/-! 15a:6–8. Anything fixed is treated as half and half, so a majority does not decide; she went to them, so they count as fixed. Meat found in the street follows the majority, nine kosher of ten shops, since it separated from its place. -/
namespace Talmud.NineShopsAndTheFixedOne
open Catalog

def paragraph6 : List String := ["ורוב", "העיר", "נמי", "אי", "דקא", "אזלי", "אינהו", "לגבה", "כל", "דפריש", "מרובא", "פריש", "לא", "צריכא", "דקא", "אזלא", "איהי", "לגבייהו", "דהוה", "ליה", "קבוע", "וא\"ר", "זירא", "כל", "קבוע", "כמחצה", "על", "מחצה", "דמי"]
def paragraph7 : List String := ["ומי", "בעינן", "תרי", "רובי", "והתניא", "תשע", "חנויות", "כולן", "מוכרות", "בשר", "שחוטה", "ואחת", "מוכרת", "בשר", "נבלה", "ולקח", "מאחת", "מהן", "ואינו", "יודע", "מאי", "זה", "מהן", "לקח", "ספיקו", "אסור", "ובנמצא", "הלך", "אחר", "הרוב"]
def paragraph8 : List String := ["וכי", "תימא", "בשאין", "דלתות", "מדינה", "נעולות", "דקא", "אתי", "לה", "רובא", "מעלמא", "והא", "א\"ר", "זירא", "אע\"פ", "שדלתות", "מדינה", "נעולות", "מעלה", "עשו", "ביוחסין"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev followMajority (fixed : Bool) (kosher total : Nat) : Bool := !fixed && 2 * kosher > total

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 21).take 2 = ["וא\"ר", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 23).take 6 = ["כל", "קבוע", "כמחצה", "על", "מחצה", "דמי"]) ∧
    (followMajority true 9 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     (words.drop 55).take 4 = ["ובנמצא", "הלך", "אחר", "הרוב"]) ∧
    (followMajority false 9 10 = true ∧ followMajority false 5 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineShopsAndTheFixedOne
