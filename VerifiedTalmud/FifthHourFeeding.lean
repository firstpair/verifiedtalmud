import VerifiedTalmud.Catalog
/-! 21a:9–10. He eats through the fourth hour and burns at the start of the sixth; the fifth lies between. For Rabbi Meir one feeds exactly as long as one eats, so the Mishna should have said eats rather than is permitted to eat. -/
namespace Talmud.FifthHourFeeding
open Catalog

def paragraph9 : List String := ["גמ׳", "כל", "שעה", "שמותר", "לאכול", "מאכיל", "הא", "כל", "שעה", "שאינו", "מותר", "לאכול", "אינו", "מאכיל", "לימא", "מתני'", "דלא", "כר'", "יהודה", "דאי", "ר'", "יהודה", "הא", "איכא", "חמש", "דאינו", "אוכל", "ומאכיל", "דתנן", "ר'", "מאיר", "אומר", "אוכלין", "כל", "חמש", "ושורפין", "בתחלת", "שש", "רבי", "יהודה", "אומר", "אוכלין", "כל", "ארבע", "ותולין", "כל", "חמש", "ושורפין", "בתחלת", "שש"]
def paragraph10 : List String := ["ואלא", "מאי", "ר'", "מאיר", "היא", "האי", "כל", "שעה", "שמותר", "לאכול", "מאכיל", "כל", "שעה", "שאוכל", "מאכיל", "מיבעי", "ליה"]

def words : List String := paragraph9 ++ paragraph10
abbrev expectedWording (meirIsAuthor saysPermitted : Bool) := !(meirIsAuthor && saysPermitted)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 21).take 3 = ["יהודה", "הא", "איכא"]) else
  if p = «rabbi-meir» then decide ((words.drop 30).take 2 = ["מאיר", "אומר"]) else
  false

theorem textualCase (lastEaten burned : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 9 = ["אוכלין", "כל", "ארבע", "ותולין", "כל", "חמש", "ושורפין", "בתחלת", "שש"]) ∧
    (lastEaten = 4 → burned = 6 → burned - lastEaten - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 61).take 6 = ["כל", "שעה", "שאוכל", "מאכיל", "מיבעי", "ליה"]) ∧
    (expectedWording true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FifthHourFeeding
