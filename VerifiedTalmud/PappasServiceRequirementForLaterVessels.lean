import VerifiedTalmud.Catalog
/-! 15a:4–5. Restrict to later vessels. Compare service alone as the test with the proposal that anointing alone would also suffice. The alternative without the limiting word would require both acts in later generations. -/
namespace Talmud.PappasServiceRequirementForLaterVessels
open Catalog

def paragraph4 : List String := ["אימא", "אותם", "במשיחה", "לדורות", "או", "במשיחה", "או", "בעבודה", "אמר", "רב", "פפא", "אמר", "קרא", "(במדבר", "ד,", "יב)", "אשר", "ישרתו", "בם", "בקדש", "תלאן", "הכתוב", "בשירות"]
def paragraph5 : List String := ["השתא", "דכתב", "רחמנא", "אשר", "ישרתו", "אותם", "למה", "לי", "אי", "לא", "כתב", "רחמנא", "אותם", "הוה", "אמינא", "הני", "הוא", "דבמשיחה", "לדורות", "במשיחה", "ובעבודה", "דהא", "כתב", "וכן", "תעשו", "מיעט", "רחמנא", "אותם", "אותם", "במשיחה", "ולא", "לדורות", "במשיחה:"]

def words : List String := paragraph4 ++ paragraph5
abbrev speaker := «rav-pappa»
abbrev eitherWay (oil service : Bool) := oil || service
abbrev bothWays (oil service : Bool) := oil && service

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 9).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (o s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 5 = ["לדורות", "או", "במשיחה", "או", "בעבודה"] ∧
     (words.drop 8).take 3 = ["אמר", "רב", "פפא"] ∧
     (words.drop 20).take 3 = ["תלאן", "הכתוב", "בשירות"]) ∧
    (speaker = «rav-pappa» ∧ (eitherWay o s ≠ s ↔ o = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

theorem consequence (o s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 41).take 3 = ["לדורות", "במשיחה", "ובעבודה"] ∧
     (words.drop 51).take 5 = ["אותם", "במשיחה", "ולא", "לדורות", "במשיחה:"]) ∧
    (bothWays o s ≠ s ↔ o = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.PappasServiceRequirementForLaterVessels
