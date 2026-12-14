import VerifiedTalmud.Catalog
/-! 30b:12. The first flag marks Hillel’s forbearance and the second Shammai’s exacting manner. The first flag marks Hillel and the second provocation; the story that follows tests Hillel with repeated provocation. -/
namespace Talmud.PatientLikeHillel
open Catalog

def words : List String := [".", "ת\"ר", "לעולם", "יהא", "אדם", "ענוותן", "כהלל", "ואל", "יהא", "קפדן", "כשמאי", "מעשה", "בשני", "בני", "אדם"]

abbrev follow (likeHillel likeShammai : Bool) := likeHillel && !likeShammai
abbrev staysPatient (isHillel provoked : Bool) := isHillel || !provoked

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 5).take 2 = ["ענוותן", "כהלל"]) else
  if p = «shammai» then decide ((words.drop 9).take 2 = ["קפדן", "כשמאי"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 2).take 5 = ["לעולם", "יהא", "אדם", "ענוותן", "כהלל"]) ∧
    (follow h s = true ↔ (h = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shammai» = true ∧
     (words.drop 7).take 4 = ["ואל", "יהא", "קפדן", "כשמאי"]) ∧
    (staysPatient true p = true ∧ staysPatient false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PatientLikeHillel
