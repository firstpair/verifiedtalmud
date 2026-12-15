import VerifiedTalmud.Catalog
/-! 17b:3–5. One charge per distinct prohibition and episode. Apply the common counting rule to known and uncertain cases, keeping offering type separate. List one episode for each of fat, blood, piggul and notar. Compare the two-act counts as well. -/
namespace Talmud.OfferingsByKindAndInterveningKnowledge
open Catalog

def paragraph3 : List String := ["כשם", "שאם", "אכל", "חלב", "וחלב", "בהעלם", "אחת", "אינו", "חייב", "אלא", "חטאת", "אחת", "כן", "על", "לא", "הודע", "שלהן", "אינו", "מביא", "אלא", "אשם", "תלוי", "אחד"]
def paragraph4 : List String := ["אם", "היתה", "ידיעה", "בינתים", "כשם", "שהוא", "מביא", "חטאת", "על", "כל", "אחת", "ואחת", "כך", "מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת"]
def paragraph5 : List String := ["כשם", "שאכל", "חלב", "ודם", "ופיגול", "ונותר", "בהעלם", "אחת", "חייב", "על", "כל", "אחת", "ואחת", "כך", "על", "לא", "הודע", "שלהן", "מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev twoActs (distinctKinds knowledge : Bool) : Nat := if distinctKinds || knowledge then 2 else 1
abbrev countByKind (episodes : List Nat) := episodes.sum

theorem textualCase (d : Bool) :
    ((words.drop 3).take 4 = ["חלב", "וחלב", "בהעלם", "אחת"] ∧
     (words.drop 20).take 3 = ["אשם", "תלוי", "אחד"] ∧
     (words.drop 23).take 4 = ["אם", "היתה", "ידיעה", "בינתים"]) ∧
    (twoActs d true > twoActs d false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 45).take 6 = ["חלב", "ודם", "ופיגול", "ונותר", "בהעלם", "אחת"] ∧
     (words.drop 61).take 7 = ["מביא", "אשם", "תלוי", "על", "כל", "אחת", "ואחת:"]) ∧
    (countByKind [1,1,1,1] = 4 ∧ twoActs true false = 2 ∧ twoActs false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferingsByKindAndInterveningKnowledge
