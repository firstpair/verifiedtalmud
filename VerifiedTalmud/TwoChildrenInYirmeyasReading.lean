import VerifiedTalmud.Catalog
/-! 47b:7. Rabbi Yirmeya assigns the negative inheritance ruling to the following son of the second husband. Use separate predicates for the two legal categories. No status is asserted for either child in the other category. -/
namespace Talmud.TwoChildrenInYirmeyasReading
open Catalog

def words : List String := ["אמר", "רבי", "ירמיה", "לא", "נצרכא", "אלא", "לבא", "אחריו", "וה\"ק", "בכור", "לכהן", "והבא", "אחריו", "אין", "בכור", "לנחלה"]

inductive Child where | uncertain | following deriving DecidableEq
abbrev redemptionSubject := Child.uncertain
abbrev inheritanceSubject := Child.following

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 5 = ["לא", "נצרכא", "אלא", "לבא", "אחריו"]) ∧
    (inheritanceSubject ≠ .uncertain) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (redeem inherit : Child → Prop) (h : redeem redemptionSubject) (k : ¬ inherit inheritanceSubject) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 9).take 7 = ["בכור", "לכהן", "והבא", "אחריו", "אין", "בכור", "לנחלה"]) ∧
    (redemptionSubject ≠ inheritanceSubject ∧ redeem .uncertain ∧ ¬ inherit .following) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, h, k⟩

end Talmud.TwoChildrenInYirmeyasReading
