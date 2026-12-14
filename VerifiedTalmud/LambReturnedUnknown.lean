import VerifiedTalmud.Catalog
/-! 118b:2–3. The first flag marks an owner who has since counted his flock; the second marks a return known to have happened. Rava’s case has no known return. The Gemara answers that the case concerns an owner who did not count. -/
namespace Talmud.LambReturnedUnknown
open Catalog

def paragraph2 : List String := ["ומי", "אמר", "רבא", "הכי", "והאמר", "רבא", "האי", "מאן", "דחזייה", "לחבריה", "דאגבה", "אימרא", "מעדרא", "דידיה", "ורמא", "ביה", "קלא", "ושדייה", "ולא", "ידע", "אי", "הדריה", "אי", "לא", "הדריה", "ומת", "או", "נגנב", "חייב", "באחריותו"]
def paragraph3 : List String := ["מאי", "לאו", "אע\"ג", "דמני", "לא", "דלא", "מני"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (ownerCounted knownReturned : Bool) := !knownReturned && !ownerCounted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["והאמר", "רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 12 = ["ולא", "ידע", "אי", "הדריה", "אי", "לא", "הדריה", "ומת", "או", "נגנב", "חייב", "באחריותו"]) ∧
    (liable c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 34).take 3 = ["לא", "דלא", "מני"]) ∧
    (liable true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LambReturnedUnknown
