import VerifiedTalmud.Catalog
/-! 5b:7–8. The flags mark a mother that is a donkey and an offspring that is a donkey. “Firstborn of a donkey” is said twice: both must be donkeys. The first flag marks a kosher mother, the second offspring that look like a kosher kind. What comes from the kosher is kosher and from the non-kosher non-kosher, whatever it looks like. -/
namespace Talmud.CowThatBoreADonkeyLikeCalf
open Catalog

def paragraph7 : List String := ["מתני׳", "פרה", "שילדה", "מין", "חמור", "וחמור", "שילדה", "כמין", "סוס", "פטורה", "מן", "הבכורה", "שנאמר", "(שמות", "י״ג:י״ג)", "פטר", "חמור", "(שמות", "לד,", "כ)", "פטר", "חמור", "שני", "פעמים", "עד", "שיהא", "היולד", "חמור", "והנולד", "חמור"]
def paragraph8 : List String := ["ומה", "הם", "באכילה", "בהמה", "טהורה", "שילדה", "כמין", "בהמה", "טמאה", "מותר", "באכילה", "וטמאה", "שילדה", "כמין", "בהמה", "טהורה", "אסור", "באכילה", "שהיוצא", "מן", "הטמא", "טמא", "והיוצא", "מן", "הטהור", "טהור:"]

def words : List String := paragraph7 ++ paragraph8
abbrev firstbornLiable (motherDonkey offspringDonkey : Bool) : Bool := motherDonkey && offspringDonkey
abbrev edible (motherKosher looksKosher : Bool) : Bool := motherKosher

theorem textualCase (m o : Bool) :
    ((words.drop 24).take 6 = ["עד", "שיהא", "היולד", "חמור", "והנולד", "חמור"]) ∧
    (firstbornLiable true true = true ∧ firstbornLiable false o = false ∧ firstbornLiable m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases o <;> decide

theorem consequence (x : Bool) :
    ((words.drop 48).take 8 = ["שהיוצא", "מן", "הטמא", "טמא", "והיוצא", "מן", "הטהור", "טהור:"]) ∧
    (edible true false = true ∧ edible false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.CowThatBoreADonkeyLikeCalf
