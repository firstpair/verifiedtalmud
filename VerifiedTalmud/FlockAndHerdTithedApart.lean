import VerifiedTalmud.Catalog
/-! 54b:1–3. A true flag marks an animal of the flock, sheep or goat; false marks the herd. The first flag marks a single name for all kinds. The second marks the plural “the first part of them.” The Rabbi Ile’a who says the same is not linked. -/
namespace Talmud.FlockAndHerdTithedApart
open Catalog

def paragraph1 : List String := ["יתעשרו", "מזה", "על", "זה", "א\"ל", "אמר", "קרא", "(ויקרא", "כז,", "לב)", "העשירי", "תן", "עשירי", "לזה", "ותן", "עשירי", "לזה", "אי", "הכי", "כבשים", "ועזים", "נמי", "וצאן", "משמע", "כל", "צאן", "אחד"]
def paragraph2 : List String := ["הכא", "נמי", "לימא", "משמע", "כל", "דגן", "אחד", "אמר", "אביי", "(במדבר", "יח,", "יב)", "ראשיתם", "וכן", "אמר", "ר'", "אילעא", "ראשיתם"]
def paragraph3 : List String := ["רבא", "אמר", "בלא", "ראשיתם", "נמי", "משמע", "כל", "דגן", "אחד", "לא", "מצית", "אמרת", "בשלמא", "התם", "אמרינן", "וצאן", "משמע", "כל", "צאן", "אחד", "דאי", "סלקא", "דעתך", "כבשים", "ועזים", "נמי", "לכתוב", "וכל", "מעשר", "בהמה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev tithedTogether (firstIsFlock secondIsFlock : Bool) := firstIsFlock == secondIsFlock
abbrev oneForAll (singleName pluralFirsts : Bool) := singleName && !pluralFirsts

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 34).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((words.drop 45).take 3 = ["רבא", "אמר", "בלא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["וצאן", "משמע", "כל", "צאן", "אחד"]) ∧
    (tithedTogether a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["הכא", "נמי", "לימא", "משמע", "כל", "דגן", "אחד"]) ∧
    (oneForAll s p = true ↔ (s = true ∧ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.FlockAndHerdTithedApart
