import VerifiedTalmud.Catalog
/-! 84b:1. The flags mark Rabbi Akiva’s view (ר"ע) and a seizure made while the debtor was alive. In his view it helps only if he seized during the debtor’s lifetime; after death the assets belong to the heirs. Rava states it in the name of Rav Naḥman (bar Ya’akov). -/
namespace Talmud.SeizureOnlyInTheDebtorsLifetime
open Catalog

def words : List String := ["ור\"ע", "תפיסה", "לא", "מהניא", "כלל", "אמר", "רבא", "אמר", "רב", "נחמן", "והוא", "שתפס", "מחיים"]

abbrev seizureEffective (akivaView seizedInLifetime : Bool) : Bool := !akivaView || seizedInLifetime
abbrev chain : List Person := [«rava», «rav-nachman-b-yaakov»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ור\"ע"]) else
  if p = «rava» then decide ((words.drop 5).take 2 = ["אמר", "רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["ור\"ע", "תפיסה", "לא", "מהניא", "כלל"]) ∧
    (seizureEffective true l = l ∧ seizureEffective false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 8 = ["אמר", "רבא", "אמר", "רב", "נחמן", "והוא", "שתפס", "מחיים"]) ∧
    (chain.length = 2 ∧ chain.head? = some «rava» ∧ chain.getLast? = some «rav-nachman-b-yaakov» ∧ seizureEffective true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeizureOnlyInTheDebtorsLifetime
