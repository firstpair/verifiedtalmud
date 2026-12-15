import VerifiedTalmud.Catalog
/-! 76a:1–2. They said to Rabbi Eliezer (ר״א, settled by the context and the English): one immerses an impure vessel to purify it, but one does not immerse a vessel in advance for when it becomes impure. The flags mark a vessel impure now and an immersion in advance. If he holds that preemptively nullified vows take effect and are then cancelled, the vessel refutes him; if he holds they never take effect, the ritual bath refutes him. -/
namespace Talmud.EliezerImmersionAndPreemptiveAnnulment
open Catalog

def paragraph1 : List String := ["אימא", "סיפא", "אמרו", "לו", "לר\"א", "אם", "מטבילין", "כלי", "טמא", "ליטהר", "יטבילו", "כלי", "לכשיטמא", "ליטהר", "שמע", "מינה", "חיילין"]
def paragraph2 : List String := ["אמרי", "רבנן", "לא", "קיימי", "להון", "בטעמיה", "דר\"א", "והכי", "קאמרי", "ליה", "מאי", "סבירא", "לך", "אי", "סבירא", "לך", "דחיילין", "ובטלין", "תהוי", "כלי", "תיובתך", "אי", "לא", "סבירא", "לך", "דחיילין", "תהוי", "מקוה", "תיובתך"]

def words : List String := paragraph1 ++ paragraph2
abbrev refutedBy (takeEffect : Bool) : String := if takeEffect then "vessel" else "ritual bath"
abbrev purifies (impureNow inAdvance : Bool) : Bool := impureNow && !inAdvance

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 1 = ["לר\"א"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 9 = ["אם", "מטבילין", "כלי", "טמא", "ליטהר", "יטבילו", "כלי", "לכשיטמא", "ליטהר"]) ∧
    (purifies true false = true ∧ purifies i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 30).take 16 = ["אי", "סבירא", "לך", "דחיילין", "ובטלין", "תהוי", "כלי", "תיובתך", "אי", "לא", "סבירא", "לך", "דחיילין", "תהוי", "מקוה", "תיובתך"]) ∧
    (refutedBy true = "vessel" ∧ refutedBy false = "ritual bath") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerImmersionAndPreemptiveAnnulment
