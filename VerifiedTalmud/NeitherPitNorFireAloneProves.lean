import VerifiedTalmud.Catalog
/-! 6a:8–11. The first flag marks a distinguishing feature of the source, the second that the derived case shares it. A pit involves no other force, while the obstacles involve another force, so the feature refutes the derivation; a shared feature would not. Fire’s way is to spread and cause damage, which the obstacles lack, so Fire alone is refuted as well; Pit, which lacks that feature yet brings liability, shows the feature is not needed, and the derivation returns. -/
namespace Talmud.NeitherPitNorFireAloneProves
open Catalog

def paragraph8 : List String := ["לעולם", "דאפקרינהו", "ולא", "דמו", "לבור", "מה", "לבור", "שכן", "אין", "כח", "אחר", "מעורב", "בו", "תאמר", "בהני", "שכח", "אחר", "מעורב", "בהן"]
def paragraph9 : List String := ["אש", "תוכיח"]
def paragraph10 : List String := ["מה", "לאש", "שכן", "דרכו", "לילך", "ולהזיק"]
def paragraph11 : List String := ["בור", "תוכיח", "וחזר", "הדין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev refutes (sourceFeature caseHasIt : Bool) : Bool := sourceFeature && !caseHasIt

theorem textualCase (f : Bool) :
    ((words.drop 7).take 6 = ["שכן", "אין", "כח", "אחר", "מעורב", "בו"]) ∧
    (refutes true false = true ∧ refutes f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (c : Bool) :
    ((words.drop 23).take 4 = ["שכן", "דרכו", "לילך", "ולהזיק"]) ∧
    (refutes true false = true ∧ refutes false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.NeitherPitNorFireAloneProves
