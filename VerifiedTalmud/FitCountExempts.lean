import VerifiedTalmud.Catalog
/-! 59b:6–10. Let c be the number already counted when one jumped back. Fewer than ten were counted, so no tithe animal had been designated. The flag records that the animal already passed in a fit count. -/
namespace Talmud.FitCountExempts
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "מנין", "הראוי", "פוטר", "מנא", "ליה", "לרבא", "הא", "אילימא", "מהא", "דתנן", "קפץ", "אחד", "מן", "המנויין", "לתוכן", "כולן", "פטורין", "מנויין", "גופייהו", "דאיפטרו", "לאו", "במנין", "הראוי"]
def paragraph7 : List String := ["ודלמא", "דעשר", "עילוייהו"]
def paragraph8 : List String := ["ההיא", "לא", "מצית", "אמרת", "הא", "תני", "מן", "המעושרין", "לתוכן"]
def paragraph9 : List String := ["ודלמא", "מאי", "מעושרין", "מעשר", "דוקא", "דיקא", "נמי", "דקתני", "ירעו"]
def paragraph10 : List String := ["אלא", "אמר", "רבא", "אמר", "קרא", "(ויקרא", "כז,", "לב)", "יעבור", "ולא", "שכבר", "עבר", "מאי", "שכבר", "עבר", "אי", "דעשר", "עילוייהו", "צריכא", "למימרא", "אלא", "לאו", "דאיפטרו", "להו", "במנין", "הראוי", "שמע", "מינה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev passesAgain (alreadyPassed : Bool) := !alreadyPassed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מנין"]) else
  false

theorem textualCase (c : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 19).take 6 = ["מנויין", "גופייהו", "דאיפטרו", "לאו", "במנין", "הראוי"]) ∧
    (c < 10 → ¬ 10 ≤ c) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 54).take 4 = ["יעבור", "ולא", "שכבר", "עבר"]) ∧
    (passesAgain a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FitCountExempts
