import VerifiedTalmud.Catalog
/-! 39b:7. Two people suffice, as for testimony. Plain Rav Naḥman is Rav Naḥman bar Yaakov. Any number of people from two upward is enough. -/
namespace Talmud.ProtestBeforeTwoWitnesses
open Catalog

def words : List String := ["אמר", "רבא", "א\"ר", "נחמן", "מחאה", "בפני", "שנים"]

abbrev validProtest (present : Nat) : Bool := decide (present ≥ 2)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["א\"ר", "נחמן"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 4).take 3 = ["מחאה", "בפני", "שנים"]) ∧
    (validProtest 2 = true ∧ validProtest 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבא", "א\"ר", "נחמן"]) ∧
    (validProtest (n + 2) = true) := by
  refine ⟨by decide, ?_⟩
  simp [validProtest]

end Talmud.ProtestBeforeTwoWitnesses
