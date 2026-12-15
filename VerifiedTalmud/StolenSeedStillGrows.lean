import VerifiedTalmud.Catalog
/-! 54b:15–17. The flags mark that the seed was planted and that the world follows its natural course. By right it should not grow, but with both it does, and the fools who misuse it will answer for it. The flags mark that the wicked treat His coin die as ownerless and that they make Him stamp it against His will, as in a child of adultery. The complaint covers both together. -/
namespace Talmud.StolenSeedStillGrows
open Catalog

def paragraph15 : List String := ["דבר", "אחר", "הרי", "שגזל", "סאה", "של", "חטים", "[והלך]", "וזרעה", "בקרקע", "דין", "הוא", "שלא", "תצמח", "אלא", "עולם", "כמנהגו", "נוהג", "והולך", "ושוטים", "שקלקלו", "עתידין", "ליתן", "את", "הדין"]
def paragraph16 : List String := ["דבר", "אחר", "הרי", "שבא", "על", "אשת", "חבירו", "דין", "הוא", "שלא", "תתעבר", "אלא", "עולם", "כמנהגו", "נוהג", "והולך", "ושוטים", "שקלקלו", "עתידין", "ליתן", "את", "הדין"]
def paragraph17 : List String := ["והיינו", "דאמר", "ריש", "לקיש", "אמר", "הקב\"ה", "לא", "דיין", "לרשעים", "שעושין", "סלע", "שלי", "פומבי", "אלא", "שמטריחין", "אותי", "ומחתימין", "אותי", "בעל", "כרחי"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev stolenSeedGrows (planted worldCourse : Bool) : Bool := planted && worldCourse
abbrev wickedBurden (useCoin forceSeal : Bool) : Bool := useCoin && forceSeal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 49).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (p w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 4 = ["שגזל", "סאה", "של", "חטים"]) ∧
    (stolenSeedGrows p w = true ↔ p = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> decide

theorem consequence (u f : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 61).take 6 = ["שמטריחין", "אותי", "ומחתימין", "אותי", "בעל", "כרחי"]) ∧
    (wickedBurden u f = true ↔ u = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases f <;> decide

end Talmud.StolenSeedStillGrows
