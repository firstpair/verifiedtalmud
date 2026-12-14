import VerifiedTalmud.Catalog
/-! 39b:13. Compare the wording of the citation with the question and the account of the ascent. The latter two add a conjunction before moon. Check that the last occurrence of sun precedes the request concerning the son of Amram, which precedes the negative alternative. -/
namespace Talmud.SunMoonAscent
open Catalog

def words : List String := ["דרש", "רבא", "ואמרי", "לה", "אמר", "רבי", "יצחק", "מאי", "דכתיב", "(חבקוק", "ג,", "יא)", "שמש", "ירח", "עמד", "זבולה", "שמש", "וירח", "בזבול", "מאי", "בעיין", "והא", "ברקיע", "קביעי", "מלמד", "שעלו", "שמש", "וירח", "מרקיע", "לזבול", "ואמרו", "לפניו", "רבונו", "של", "עולם", "אם", "אתה", "עושה", "דין", "לבן", "עמרם", "אנו", "מאירים", "ואם", "לאו", "אין", "אנו", "מאירין"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def afterSun := (List.range words.length).filter fun i => letters (words.getD i "") == letters "שמש"

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 6).take 1 = ["יצחק"]) else
  if p = «moses» then decide ((words.drop 39).take 2 = ["לבן", "עמרם"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «moses» = true ∧
     (words.drop 12).take 4 = ["שמש", "ירח", "עמד", "זבולה"] ∧
     (words.drop 16).take 3 = ["שמש", "וירח", "בזבול"] ∧
     (words.drop 25).take 5 = ["שעלו", "שמש", "וירח", "מרקיע", "לזבול"]) ∧
    (afterSun.map (fun n => letters (words.getD (n+1) "")) = ["ירח","וירח","וירח"].map letters) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     inPassage «moses» = true ∧
     (words.drop 35).take 8 = ["אם", "אתה", "עושה", "דין", "לבן", "עמרם", "אנו", "מאירים"] ∧
     (words.drop 43).take 5 = ["ואם", "לאו", "אין", "אנו", "מאירין"]) ∧
    (afterSun.getLast? = some 26 ∧ 26 < 39 ∧ 39 < 43) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SunMoonAscent
