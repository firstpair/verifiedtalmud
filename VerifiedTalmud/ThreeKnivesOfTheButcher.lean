import VerifiedTalmud.Catalog
/-! 8b:8–9. One to slaughter, one to cut meat and one to cut forbidden fats. The first flag marks a single knife for both, the second that fats are cut before meat. Two separate knives give a sign that prevents the mistake. -/
namespace Talmud.ThreeKnivesOfTheButcher
open Catalog

def paragraph8 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "הטבח", "צריך", "שלשה", "סכינין", "אחת", "ששוחט", "בה", "ואחד", "שמחתך", "בה", "בשר", "ואחד", "שמחתך", "בה", "חלבים"]
def paragraph9 : List String := ["וליתקן", "ליה", "חדא", "וליחתוך", "בה", "בשר", "והדר", "ליחתוך", "בה", "חלבים", "גזירה", "שמא", "יחתוך", "חלבים", "ואחר", "כך", "בשר", "השתא", "נמי", "מיחלף", "ליה", "כיון", "דאצרכינהו", "תרי", "אית", "ליה", "היכרא"]

def words : List String := paragraph8 ++ paragraph9
abbrev mixRisk (oneKnife fatFirst : Bool) := oneKnife && fatFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 4 = ["רב", "יהודה", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "הטבח"]) else
  false

theorem textualCase (s m f : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["הטבח", "צריך", "שלשה", "סכינין"]) ∧
    (s = 1 → m = 1 → f = 1 → s + m + f = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o f : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 30).take 7 = ["גזירה", "שמא", "יחתוך", "חלבים", "ואחר", "כך", "בשר"]) ∧
    (mixRisk o f = true ↔ (o = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.ThreeKnivesOfTheButcher
