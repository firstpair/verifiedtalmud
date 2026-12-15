import VerifiedTalmud.Catalog
/-! 51b:8–10. The first flag marks a limb that decayed while the person lived, the second that he later died. Rava’s dilemma concerns only the combination of the two. The first flag marks the category of a corpse, the second that of a living person. Only a corpse, not a living person, has the halakha of dust. -/
namespace Talmud.DecayedWhileAliveThenDied
open Catalog

def paragraph8 : List String := ["בעי", "רבא", "הרקיב", "כשהוא", "חי", "וחזר", "ומת", "מהו", "כי", "גמירי", "רקב", "דאירקיב", "כשהוא", "מת", "או", "דלמא", "השתא", "מיהא", "הא", "מיית"]
def paragraph9 : List String := ["ת\"ש", "לא", "אם", "אמרת", "במת", "שיש", "לו", "רוב", "ורובע", "ומלא", "תרווד", "רקב", "תאמר", "בחי", "כו'"]
def paragraph10 : List String := ["טעמא", "משום", "חי", "הא", "מת", "יש", "לו", "רקב", "מי", "קתני", "הא", "מת", "הא", "קא", "משמע", "לן", "דשום", "מת", "יש", "לו", "רקב", "שום", "חי", "אין", "לו", "רקב"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev ravaAsks (decayedAlive diedLater : Bool) : Bool := decayedAlive && diedLater
abbrev hasDust (corpseCategory livingCategory : Bool) : Bool := corpseCategory && !livingCategory

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["בעי", "רבא", "הרקיב", "כשהוא", "חי", "וחזר", "ומת", "מהו"]) ∧
    (ravaAsks true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 51).take 10 = ["דשום", "מת", "יש", "לו", "רקב", "שום", "חי", "אין", "לו", "רקב"]) ∧
    (hasDust c true = false ∧ hasDust true false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DecayedWhileAliveThenDied
