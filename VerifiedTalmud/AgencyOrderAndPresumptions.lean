import VerifiedTalmud.Catalog
/-! 79a:1–2, 79a:19. In the two agency cases, record which parties need a divorce for full release. Under uncertainty either both give one or, calling the one who withdraws first, only he does so and the other marries. The proposed analogy between Rav and Shmuel and the two property rulings is challenged. Model Rav’s reply by allowing a prior possession presumption for a gift while relying on present maturity for the personal question. -/
namespace Talmud.AgencyOrderAndPresumptions
open Catalog

def paragraph1 : List String := ["שניהם", "נותנים", "גט", "ואם", "רצו", "אחד", "נותן", "גט", "ואחד", "כונס"]
def paragraph2 : List String := ["וכן", "האשה", "שנתנה", "רשות", "לשלוחה", "לקדשה", "והלכה", "וקדשה", "את", "עצמה", "אם", "שלה", "קדמו", "קדושיה", "קידושין", "ואם", "של", "שלוחה", "קדמו", "קידושיו", "קידושין", "ואם", "אינן", "יודעין", "שניהם", "נותנים", "לה", "גט", "ואם", "רצו", "אחד", "נותן", "לה", "גט", "ואחד", "כונס"]
def paragraph19 : List String := ["נימא", "כתנאי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph19
def context78bp14 : List String := ["מתני׳", "מי", "שנתן", "רשות", "לשלוחו", "לקדש", "את", "בתו", "והלך", "הוא", "וקדשה", "אם", "שלו", "קדמו", "קידושיו", "קידושין", "ואם", "של", "שלוחו", "קדמו", "קידושיו", "קידושין", "ואם", "אינו", "ידוע"]
def context79ap5 : List String := ["איתמר", "קידשה", "אביה", "בדרך", "וקידשה", "עצמה", "בעיר", "והרי", "היא", "בוגרת", "רב", "אמר", "הרי", "היא", "בוגרת", "לפנינו", "ושמואל", "אמר", "חיישינן", "לקידושי", "שניהם"]
def context79bp1 : List String := ["מי", "מוציא", "מיד", "מי"]
def context79bp3 : List String := ["נימא", "רב", "דאמר", "כרבי", "נתן", "ושמואל", "דאמר", "כר'", "יעקב", "אמר", "לך", "רב", "אנא", "דאמרי", "אפילו", "כרבי", "יעקב", "עד", "כאן", "לא", "קאמר", "ר'", "יעקב", "התם", "דאיכא", "למימר", "העמד", "ממון", "על", "חזקתו", "אבל", "הכא", "מי", "נימא", "העמד", "גוף", "על", "חזקתו"]
def releases (_father : Bool) (priority : Option Bool) (oneMarries : Bool) :=
  match priority with
  | some personal => (personal,!personal)
  | none => (true,!oneMarries)
def usePresent (favorPresent property : Bool) := favorPresent && !property
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context79ap5.drop 10).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((context79ap5.drop 16).take 2 = ["ושמואל", "אמר"]) else
  false

theorem twoAgents (father one : Bool) (p : Option Bool) :
    ((words.drop 0).take 3 = ["שניהם", "נותנים", "גט"] ∧
     (words.drop 31).take 7 = ["ואם", "אינן", "יודעין", "שניהם", "נותנים", "לה", "גט"]) ∧
    (((context78bp14.drop 1).take 7 = ["מי", "שנתן", "רשות", "לשלוחו", "לקדש", "את", "בתו"]) ∧ (releases true p one = releases false p one ∧ releases father none one = (true,!one))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

theorem distinctPresumptions  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 46).take 2 = ["נימא", "כתנאי"]) ∧
    (((context79bp1.drop 0).take 4 = ["מי", "מוציא", "מיד", "מי"] ∧ (context79bp3.drop 26).take 4 = ["העמד", "ממון", "על", "חזקתו"]) ∧ (usePresent true false ≠ usePresent true true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AgencyOrderAndPresumptions
