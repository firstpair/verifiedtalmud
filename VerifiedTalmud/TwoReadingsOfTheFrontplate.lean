import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 23b:1–2, 23b:3–4, 23b:5, 23b:6–7. Limit the elimination argument to the three faults named here. The first two have their own clauses of nonacceptance. In the case of the paschal offering, the argument needs a reference both to corpse impurity and to the owner. Identifying the offering alone supplies neither. Compare requiring a communal exception for this exact impurity with allowing one for the general category. Distinguish the sacred objects from those consecrating them. If the class suffices, the exclusion under discussion can concern another impurity, leaving the proposed conclusion about owners with corpse impurity undetermined. -/
namespace Talmud.TwoReadingsOfTheFrontplate
open Catalog

def paragraph1 : List String := ["אם", "עון", "פיגול", "הרי", "כבר", "נאמר", "(ויקרא", "ז,", "יח)", "לא", "יחשב", "אם", "עון", "נותר", "הרי", "כבר", "נאמר", "(ויקרא", "ז,", "יח)", "לא", "ירצה"]
def paragraph2 : List String := ["הא", "אינו", "נושא", "אלא", "עון", "טומאה", "שהותרה", "מכללה", "בצבור"]
def paragraph3 : List String := ["מאי", "טומאה", "אילימא", "מטומאת", "שרץ", "היכא", "אישתרי", "אלא", "טומאת", "מת", "ולאו", "כגון", "שנטמאו", "בעלים", "במת", "אלמא", "נטמאו", "בעלים", "במת", "משלחין", "קרבנותיהן"]
def paragraph4 : List String := ["ובמאי", "אי", "בנזיר", "(במדבר", "ו,", "ט)", "וכי", "ימות", "מת", "עליו", "אמר", "רחמנא", "אלא", "לעושה", "פסח", "(ולאו", "כגון", "שנטמאו", "בעלים", "במת)"]
def paragraph5 : List String := ["לעולם", "בשרץ", "ושם", "טומאה", "בעולם"]
def paragraph6 : List String := ["ואיכא", "דדייק", "ומייתי", "הכי", "עון", "הקדשים", "אין", "עון", "מקדישין", "לא", "מאי", "טומאה", "אילימא", "טומאת", "שרץ", "מי", "אישתריא", "בציבור", "אלא", "לאו", "טומאת", "מת", "ועון", "קדשים", "אין", "עון", "מקדישים", "לא"]
def paragraph7 : List String := ["לעולם", "טומאת", "שרץ", "ושם", "טומאה", "בעולם:"]
def context23ap3 : List String := ["זקני", "דרום", "לא", "מקשי", "וכי", "לא", "מקשי", "נמי", "מהא", "נמי", "אית", "להו", "פירכא", "ומה", "במקום", "שנטמאו", "בעלים", "בשרץ", "שמשלחין", "קרבנותיהם", "לכתחילה", "כהן", "שנטמא", "בשרץ", "אינו", "מרצה", "מקום", "שנטמאו", "בעלים", "במת", "שאין", "משלחין", "קרבנותיהן", "לכתחילה", "כהן", "שנטמא", "במת", "אינו", "דין", "שאינו", "מרצה"]
def context23ap11 : List String := ["תא", "שמע", "(שמות", "כח,", "לח)", "ונשא", "אהרן", "את", "עון", "הקדשי'", "וכי", "איזהו", "עון", "נושא"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

inductive Fault where
  | late | leftover | impure
  deriving DecidableEq
def remaining (f : Fault) := !(decide (f = .late) || decide (f = .leftover))
def broad (actual category : Bool) := actual || category

def inPassage (p : Person) : Bool :=
  if p = «elders-of-the-south» then decide ((context23ap3.drop 0).take 2 = ["זקני", "דרום"]) else
  false

theorem elimination (f : Fault) :
    ((context23ap11.drop 10).take 4 = ["וכי", "איזהו", "עון", "נושא"] ∧
     (words.drop 0).take 3 = ["אם", "עון", "פיגול"] ∧
     (words.drop 11).take 3 = ["אם", "עון", "נותר"] ∧
     (words.drop 22).take 6 = ["הא", "אינו", "נושא", "אלא", "עון", "טומאה"]) ∧
    (remaining f = true ↔ f = .impure) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem firstDirection (paschal corpse owner : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (words.drop 46).take 6 = ["אלמא", "נטמאו", "בעלים", "במת", "משלחין", "קרבנותיהן"] ∧
     (words.drop 64).take 3 = ["אלא", "לעושה", "פסח"]) ∧
    ((paschal && corpse && owner) ≠ paschal ↔ paschal = true ∧ (corpse = false ∨ owner = false)) := by
  refine ⟨by decide, ?_⟩
  cases paschal <;> cases corpse <;> cases owner <;> decide

theorem categoryName (actual category : Bool) :
    ((words.drop 72).take 5 = ["לעולם", "בשרץ", "ושם", "טומאה", "בעולם"]) ∧
    (broad actual category ≠ actual ↔ actual = false ∧ category = true) := by
  refine ⟨by decide, ?_⟩
  cases actual <;> cases category <;> decide

theorem oppositeDirection (objects general : Bool) :
    (inPassage «elders-of-the-south» = true ∧
     (words.drop 81).take 6 = ["עון", "הקדשים", "אין", "עון", "מקדישין", "לא"] ∧
     (words.drop 105).take 6 = ["לעולם", "טומאת", "שרץ", "ושם", "טומאה", "בעולם:"]) ∧
    ((objects && broad false general) ≠ (objects && false) ↔ objects = true ∧ general = true) := by
  refine ⟨by decide, ?_⟩
  cases objects <;> cases general <;> decide

end Talmud.TwoReadingsOfTheFrontplate
