import VerifiedTalmud.Catalog
/-! 59b:1, 59b:4–5. Complete the report taught before Rav Sheshet by Rabbi Shimon ben Yehuda in Rabbi Shimon’s name. Under that proposal the erroneous designation requires displacement of the true tenth in either case. Offering eligibility supplies a separate possible distinction. When eleven emerges the tenth has already been identified. At nine it has not. Under this alternative only the earlier error can take effect without displacement. This blocks the proposed inference. -/
namespace Talmud.CallingNineAndElevenTen
open Catalog

def paragraph1 : List String := ["אף", "התשיעי", "אינו", "קדוש", "אלא", "א\"כ", "נעקר", "שם", "עשירי", "הימנו", "והדין", "נותן"]
def paragraph4 : List String := ["אי", "נמי", "אחד", "עשר", "דאיברר", "ליה", "עשירי", "אי", "נעקר", "שם", "עשירי", "הימנו", "אין", "אי", "לא", "לא"]
def paragraph5 : List String := ["תשיעי", "דאכתי", "לא", "איברר", "ליה", "עשירי", "ואע\"ג", "דלא", "נעקר", "שם", "עשירי", "הימנו", "תו", "לא", "מידי"]
def context59ap8 : List String := ["תני", "תנא", "קמיה", "דרב", "ששת", "הא", "מני", "ר\"ש", "בן", "יהודה", "היא", "דתניא", "ר\"ש", "בן", "יהודה", "אומר", "משום", "ר\"ש"]
def context59bp2 : List String := ["ומה", "אחד", "עשר", "שהוא", "עושה", "קדושה", "ליקרב", "אינו", "קדוש", "אלא", "א\"כ", "נעקר", "שם", "עשירי", "הימנו", "תשיעי", "שאין", "עושה", "קדושה", "ליקרב", "אינו", "דין", "שאם", "נעקר", "שם", "עשירי", "הימנו", "אין", "אי", "לא", "לא"]
def context59bp3 : List String := ["היא", "הנותנת", "אחד", "עשר", "שהוא", "עושה", "קדושה", "ליקרב", "אי", "נעקר", "שם", "עשירי", "הימנו", "אין", "אי", "לא", "לא", "תשיעי", "שאינו", "עושה", "קדושה", "ליקרב", "אע\"ג", "דלא", "נעקר", "שם", "עשירי", "הימנו"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5

def requiresRemoval (later uniform : Bool) := later || uniform
def takesEffect (later uniform displaced : Bool) := !requiresRemoval later uniform || displaced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((context59ap8.drop 12).take 4 = ["ר\"ש", "בן", "יהודה", "אומר"]) else
  if p = «shimon-bar-yochai» then decide ((context59ap8.drop 16).take 2 = ["משום", "ר\"ש"]) else
  if p = «rav-sheshet» then decide ((context59ap8.drop 2).take 3 = ["קמיה", "דרב", "ששת"]) else
  false

theorem proposed (displaced : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context59bp2.drop 1).take 6 = ["אחד", "עשר", "שהוא", "עושה", "קדושה", "ליקרב"] ∧
     (context59bp3.drop 17).take 5 = ["תשיעי", "שאינו", "עושה", "קדושה", "ליקרב"] ∧
     (words.drop 0).take 10 = ["אף", "התשיעי", "אינו", "קדוש", "אלא", "א\"כ", "נעקר", "שם", "עשירי", "הימנו"]) ∧
    (takesEffect true true displaced = takesEffect false true displaced ∧ takesEffect false true displaced = displaced) := by
  refine ⟨by decide, ?_⟩
  cases displaced <;> decide

theorem timing (later displaced : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["אחד", "עשר", "דאיברר", "ליה", "עשירי"] ∧
     (words.drop 28).take 6 = ["תשיעי", "דאכתי", "לא", "איברר", "ליה", "עשירי"]) ∧
    (takesEffect later false displaced ≠ takesEffect later true displaced ↔ later = false ∧ displaced = false) := by
  refine ⟨by decide, ?_⟩
  cases later <;> cases displaced <;> decide

end Talmud.CallingNineAndElevenTen
