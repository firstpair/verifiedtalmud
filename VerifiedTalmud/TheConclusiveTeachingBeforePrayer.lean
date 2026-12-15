import VerifiedTalmud.Catalog
/-! 31a:9. Read Huna in the repeated formula as Rav Huna and Zeira as Rabbi Zeira following the aligned translation. Restrict to the specified blood of a living consecrated animal. The second flag assumes the independent conditions of misuse. -/
namespace Talmud.TheConclusiveTeachingBeforePrayer
open Catalog

def words : List String := ["ואב\"א", "כי", "הא", "דרב", "הונא", "דא\"ר", "הונא", "א\"ר", "זעירא", "המקיז", "דם", "בבהמת", "קדשים", "אסור", "בהנאה", "ומועלין", "בו"]

abbrev report := (words.drop 5).take 4
abbrev misuse (benefit conditions : Bool) := benefit && conditions

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["דרב", "הונא"]) else
  if p = «rav-zera» then decide ((words.drop 7).take 2 = ["א\"ר", "זעירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 3).take 6 = ["דרב", "הונא", "דא\"ר", "הונא", "א\"ר", "זעירא"]) ∧
    (report = ["דא\"ר","הונא","א\"ר","זעירא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 8 = ["המקיז", "דם", "בבהמת", "קדשים", "אסור", "בהנאה", "ומועלין", "בו"]) ∧
    (misuse b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.TheConclusiveTeachingBeforePrayer
