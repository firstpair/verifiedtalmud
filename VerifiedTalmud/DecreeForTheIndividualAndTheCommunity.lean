import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:10–12. The first flag marks repentance between Rosh HaShana and Yom Kippur, the second a whole community. An individual is forgiven only if he repents in time; the community’s sentence can be torn up. The amount decreed on Rosh HaShana is fixed: repentance changes when and where it falls, not how much. The definition returns the decreed amount whatever the people do. -/
namespace Talmud.DecreeForTheIndividualAndTheCommunity
open Catalog

def paragraph10 : List String := ["מיתיבי", "השב", "בינתים", "מוחלין", "לו", "לא", "שב", "בינתים", "אפילו", "הביא", "כל", "אילי", "נביות", "שבעולם", "אין", "מוחלין", "לו", "לא", "קשיא", "הא", "ביחיד", "הא", "בצבור"]
def paragraph11 : List String := ["מיתיבי", "(דברים", "יא,", "יב)", "עיני", "ה'", "אלהיך", "בה", "עתים", "לטובה", "עתים", "לרעה", "עתים", "לטובה", "כיצד", "הרי", "שהיו", "ישראל", "רשעים", "גמורין", "בראש", "השנה", "ופסקו", "להם", "גשמים", "מועטים", "לסוף", "חזרו", "בהן", "להוסיף", "עליהן", "אי", "אפשר", "שכבר", "נגזרה", "גזרה", "אלא", "הקב\"ה", "מורידן", "בזמנן", "על", "הארץ", "הצריכה", "להן", "הכל", "לפי", "הארץ"]
def paragraph12 : List String := ["עתים", "לרעה", "כיצד", "הרי", "שהיו", "ישראל", "צדיקים", "גמורין", "בר\"ה", "ופסקו", "עליהן", "גשמים", "מרובין", "לסוף", "חזרו", "בהן", "לפחות", "מהן", "אי", "אפשר", "שכבר", "נגזרה", "גזרה", "אלא", "הקב\"ה", "מורידן", "שלא", "בזמנן", "על", "הארץ", "שאינה", "צריכה", "להן"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev forgiven (repented community : Bool) : Bool := repented || community
abbrev rainAmount (decreed : Nat) (_repented : Bool) : Nat := decreed


def participant (p : Person) : Bool :=
  if p = «nebaioth» then decide ((paragraph10.drop 12).take 1 = ["נביות"]) else
  false

theorem textualCase (c : Bool) :
    (participant «nebaioth» = true) ∧
    (((words.drop 19).take 4 = ["הא", "ביחיד", "הא", "בצבור"]) ∧
    (forgiven false c = c ∧ forgiven true c = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Nat) :
    (participant «nebaioth» = true) ∧
    (((words.drop 52).take 4 = ["להוסיף", "עליהן", "אי", "אפשר"]) ∧
    (rainAmount n true = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.DecreeForTheIndividualAndTheCommunity
