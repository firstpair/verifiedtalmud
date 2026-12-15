import VerifiedTalmud.Catalog
/-! 26b:21–22. The second ram serves as the guilt offering. The monetary payment accompanies it. Record the difficulty before resolution. The earlier clause was read as restitution and the later as the ram. -/
namespace Talmud.TheTwoReferentsOfMisuse
open Catalog

def paragraph21 : List String := ["במאי", "אוקימתא", "למעילתו", "דרישא", "גזילו", "אימא", "סיפא", "אחד", "לאשם", "ואחד", "לחולין", "אם", "היה", "של", "אשם", "יפה", "שתי", "סלעים", "יקרב", "לאשמו", "והשני", "למעילה", "ויביא", "עמה", "סלע", "וחומשה"]
def paragraph22 : List String := ["אלמא", "מעילתו", "איל", "אשם", "רישא", "קרי", "ליה", "למעילתו", "גזילו"]

def words : List String := paragraph21 ++ paragraph22
inductive Referent where | restitution | ram deriving DecidableEq
abbrev referent (later : Bool) := if later then Referent.ram else Referent.restitution

theorem textualCase  :
    ((words.drop 20).take 6 = ["והשני", "למעילה", "ויביא", "עמה", "סלע", "וחומשה"] ∧
     (words.drop 26).take 4 = ["אלמא", "מעילתו", "איל", "אשם"]) ∧
    (referent true = .ram) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 30).take 5 = ["רישא", "קרי", "ליה", "למעילתו", "גזילו"]) ∧
    (referent c ≠ referent (!c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheTwoReferentsOfMisuse
