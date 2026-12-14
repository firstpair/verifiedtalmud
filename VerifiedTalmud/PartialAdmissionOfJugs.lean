import VerifiedTalmud.Catalog
/-! 108b:5–6. First flag: the view of Admon; second: the admission is of the same kind as the claim. Admon requires an oath for any partial admission; the Rabbis require it only when the admission is of the kind claimed. The Rabbi Gamliel who agrees with Admon is left unnamed, since the mishna does not show which Rabban Gamliel he is. By the Rabbis’ reasoning, one who admits only the barley in a claim of wheat and barley is exempt, as his admission is not of the kind of the wheat. -/
namespace Talmud.PartialAdmissionOfJugs
open Catalog

def paragraph5 : List String := ["מתני׳", "הטוען", "את", "חבירו", "כדי", "שמן", "והודה", "בקנקנים", "אדמון", "אומר", "הואיל", "והודה", "במקצת", "הטענה", "ישבע", "וחכ\"א", "אין", "הודאת", "מקצת", "ממין", "הטענה", "אמר", "רבן", "גמליאל", "רואה", "אני", "את", "דברי", "אדמון:"]
def paragraph6 : List String := ["גמ׳", "שמע", "מינה", "לרבנן", "טענו", "חטין", "ושעורין", "והודה", "בשעורין", "פטור"]

def words : List String := paragraph5 ++ paragraph6
abbrev oath (admonView sameKind : Bool) : Bool := admonView || sameKind

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 8).take 1 = ["אדמון"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 10).take 5 = ["הואיל", "והודה", "במקצת", "הטענה", "ישבע"]) ∧
    (oath true k = true ∧ oath false false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «admon» = true ∧
     (words.drop 33).take 6 = ["טענו", "חטין", "ושעורין", "והודה", "בשעורין", "פטור"]) ∧
    (oath false false = false ∧ oath false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartialAdmissionOfJugs
