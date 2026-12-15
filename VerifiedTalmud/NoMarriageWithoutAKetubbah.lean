import VerifiedTalmud.Catalog
/-! 89a:8–9. First flag: she has a ketubba; second: Rabbi Meir’s view. He forbids keeping a wife even one hour without a ketubba. First flag: she sold the benefit of her ketubba; second: the buyers can collect it from him on divorce. Since the buyers would collect it, divorce is not easy for him. -/
namespace Talmud.NoMarriageWithoutAKetubbah
open Catalog

def paragraph8 : List String := ["ותזבין", "כתובתה", "בטובת", "הנאה", "ותתן", "ליה", "הא", "מני", "רבי", "מאיר", "היא", "דאמר", "אסור", "לו", "לאדם", "שישהא", "את", "אשתו", "אפילו", "שעה", "אחת", "בלא", "כתובה"]
def paragraph9 : List String := ["וטעמא", "מאי", "כדי", "שלא", "תהא", "קלה", "בעיניו", "להוציאה", "הכא", "לא", "מגרש", "לה", "דאי", "מגרש", "לה", "אתו", "הנך", "דזבני", "גבו", "לה", "לכתובתה", "מיניה"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayStay (hasKetubbah meirView : Bool) : Bool := hasKetubbah || !meirView
abbrev easyDivorce (soldKetubbah : Bool) (buyersCollect : Bool) : Bool := soldKetubbah && !buyersCollect

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 11 = ["אסור", "לו", "לאדם", "שישהא", "את", "אשתו", "אפילו", "שעה", "אחת", "בלא", "כתובה"]) ∧
    (mayStay false true = false ∧ mayStay true m = true ∧ mayStay false false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 35).take 10 = ["דאי", "מגרש", "לה", "אתו", "הנך", "דזבני", "גבו", "לה", "לכתובתה", "מיניה"]) ∧
    (easyDivorce true true = false ∧ easyDivorce true false = true ∧ easyDivorce false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NoMarriageWithoutAKetubbah
