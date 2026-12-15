import VerifiedTalmud.Catalog
/-! 39b:18. A chain of four: Rabbi Zeira, Rabbi Ḥanina, Rav Ashi and Rabbi (Yehuda HaNasi); the ruling is Rabbi’s. Rabbi Ḥanina and this early Rav Ashi are left unnamed, since the chain does not settle which entries they are. A slave who married a free woman in the presence of his master; the flags mark the marriage and the master’s presence. The ruling itself follows past this paragraph. -/
namespace Talmud.SlaveWhoMarriedAFreeWoman
open Catalog

def words : List String := ["אמר", "ר'", "זירא", "אמר", "ר'", "חנינא", "אמר", "רב", "אשי", "אמר", "רבי", "עבד", "שנשא", "את", "בת", "חורין", "בפני", "רבו"]

abbrev source (p : Person) : Bool := decide (p = «rabi»)
abbrev chainLinks : Nat := 4
abbrev caseHolds (marriedFree masterPresent : Bool) : Bool := marriedFree && masterPresent

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabi» then decide ((words.drop 9).take 3 = ["אמר", "רבי", "עבד"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 3 = ["אמר", "רבי", "עבד"]) ∧
    (chainLinks = 4 ∧ ∀ p : Person, source p = true → p = «rabi») := by
  refine ⟨by decide, ?_⟩
  refine ⟨rfl, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (m : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 11).take 7 = ["עבד", "שנשא", "את", "בת", "חורין", "בפני", "רבו"]) ∧
    (caseHolds true m = m ∧ caseHolds false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SlaveWhoMarriedAFreeWoman
