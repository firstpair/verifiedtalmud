import VerifiedTalmud.Catalog
/-! 74a:10–12. The amounts are one hundred and two hundred dinars. The smaller claim is contained in the larger. A true flag marks the first pair. Rav Aḥa son of Rav Ika uses this to question the source of Rava’s inference before Rav Ashi. -/
namespace Talmud.MiddleWitnessesNotContradicted
open Catalog

def paragraph10 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרב", "איקא", "לרב", "אשי", "דוקיא", "דרבא", "מהיכא", "אילימא", "מרישא", "רישא", "מי", "קא", "מתכחשי", "מציעאי"]
def paragraph11 : List String := ["כיון", "דאי", "לא", "מתזמי", "סהדותא", "כוותייהו", "קא", "קיימא", "דדינא", "כוותייהו", "פסקינן", "דיש", "בכלל", "מאתים", "מנה"]
def paragraph12 : List String := ["הלכך", "קמאי", "הוא", "דקא", "מתכחשי", "מציעאי", "לא", "מתכחשי", "מידי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev contradicted (first : Bool) := first

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 1).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «rav-ashi» then decide ((words.drop 6).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 9).take 1 = ["דרבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 4 = ["דיש", "בכלל", "מאתים", "מנה"]) ∧
    (a = 200 → b = 100 → b ≤ a ∧ a - b = 100) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 33).take 9 = ["הלכך", "קמאי", "הוא", "דקא", "מתכחשי", "מציעאי", "לא", "מתכחשי", "מידי"]) ∧
    (contradicted f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MiddleWitnessesNotContradicted
