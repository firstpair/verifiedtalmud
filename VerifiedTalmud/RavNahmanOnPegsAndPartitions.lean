import VerifiedTalmud.Catalog
/-! 72b:3–4. In the version where Rav Naḥman says the dispute applies even to a partition of pegs. The first flag marks a solid partition, the second a partition of pegs. To show the strength of Beit Hillel, who are lenient even with a full partition. -/
namespace Talmud.RavNahmanOnPegsAndPartitions
open Catalog

def paragraph3 : List String := ["להך", "לישנא", "דאמר", "רב", "נחמן", "אף", "במסיפס", "מחלוקת", "לימא", "תהוי", "תיובתא"]
def paragraph4 : List String := ["אמר", "לך", "רב", "נחמן", "פליגי", "במחיצה", "והוא", "הדין", "במסיפס", "והאי", "דקא", "מיפלגי", "במחיצה", "להודיעך", "כחן", "דבית", "הלל"]

def words : List String := paragraph3 ++ paragraph4
abbrev disputeApplies (partition pegs : Bool) : Bool := partition || pegs
abbrev showsHillelStrength (partitionCase hillelLenient : Bool) : Bool := partitionCase && hillelLenient
abbrev holder : Person := «rav-nachman-b-yaakov»

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 3 = ["דאמר", "רב", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 8 = ["להך", "לישנא", "דאמר", "רב", "נחמן", "אף", "במסיפס", "מחלוקת"]) ∧
    (holder = «rav-nachman-b-yaakov» ∧ disputeApplies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 4 = ["להודיעך", "כחן", "דבית", "הלל"]) ∧
    (showsHillelStrength true true = true ∧ showsHillelStrength false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavNahmanOnPegsAndPartitions
