import VerifiedTalmud.Catalog
/-! 51a:20–22. The flags mark Rabbi Meir’s view and that she married a man unfit for her. Married to an Israelite she pays only the principal; married to an unfit man she pays principal and fifth, and her death is by strangulation. Same flags. The Rabbis: both pay the principal without the fifth, and both are executed by burning. -/
namespace Talmud.MeirOnThePriestsDaughterWhoAteTeruma
open Catalog

def paragraph20 : List String := ["ודלא", "כר\"מ", "דתניא", "בת", "כהן", "שניסת", "לישראל", "ואכלה", "תרומה", "משלמת", "את", "הקרן", "ואינה", "משלמת", "את", "החומש", "ומיתתה", "בשריפה"]
def paragraph21 : List String := ["ניסת", "לאחד", "מן", "הפסולין", "משלמת", "קרן", "וחומש", "ומיתתה", "בחנק", "דברי", "ר'", "מאיר"]
def paragraph22 : List String := ["וחכמים", "אומרים", "זו", "וזו", "משלמות", "קרן", "ולא", "חומש", "ומיתתן", "בשריפה"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev paysFifth (meirView flawedHusband : Bool) : Bool := meirView && flawedHusband
abbrev burned (meirView flawedHusband : Bool) : Bool := !meirView || !flawedHusband

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 29).take 1 = ["מאיר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 22).take 8 = ["משלמת", "קרן", "וחומש", "ומיתתה", "בחנק", "דברי", "ר'", "מאיר"]) ∧
    (paysFifth true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 32).take 8 = ["זו", "וזו", "משלמות", "קרן", "ולא", "חומש", "ומיתתן", "בשריפה"]) ∧
    (burned false f = true ∧ paysFifth false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MeirOnThePriestsDaughterWhoAteTeruma
