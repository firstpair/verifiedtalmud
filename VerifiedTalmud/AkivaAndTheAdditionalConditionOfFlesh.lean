import VerifiedTalmud.Catalog
/-! 128b:12. Requiring flesh in addition to sinews and bones changes the classification exactly for a specimen having both of the latter but no flesh. Adding flesh to the stricter test produces exactly the original two-feature test. In particular it cannot compensate for either missing feature. -/
namespace Talmud.AkivaAndTheAdditionalConditionOfFlesh
open Catalog

def words : List String := ["ר'", "עקיבא", "אומר", "בהמה", "מה", "בהמה", "גידים", "ועצמות", "אף", "כל", "גידים", "ועצמות", "רבי", "אומר", "בהמה", "מה", "בהמה", "בשר", "גידים", "ועצמות", "אף", "כל", "בשר", "גידים", "ועצמות"]

def qualifies (requireFlesh sinews bones flesh : Bool) := sinews && bones && (!requireFlesh || flesh)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase (s b f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 4 = ["מה", "בהמה", "גידים", "ועצמות"] ∧
     (words.drop 15).take 5 = ["מה", "בהמה", "בשר", "גידים", "ועצמות"]) ∧
    (qualifies false s b f ≠ qualifies true s b f ↔ s = true ∧ b = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases f <;> decide

theorem consequence (s b f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 4 = ["אף", "כל", "גידים", "ועצמות"] ∧
     (words.drop 20).take 5 = ["אף", "כל", "בשר", "גידים", "ועצמות"]) ∧
    (qualifies true s b true = qualifies false s b f ∧ (qualifies true s false true = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> cases f <;> decide

end Talmud.AkivaAndTheAdditionalConditionOfFlesh
