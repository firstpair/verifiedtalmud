import VerifiedTalmud.Catalog
/-! 34a:13. An ox worth two hundred gored an ox worth two hundred, and the carcass is worth nothing. Rabbi Meir applies the verse “they shall sell the live ox and divide its money”: two hundred divided between two owners gives each one hundred. The live ox and the carcass are divided together; the carcass is worth nothing, so the whole sum to divide is the two hundred of the live ox. -/
namespace Talmud.GoringOxesOfTwoHundred
open Catalog

def words : List String := ["מתני׳", "שור", "שוה", "מאתים", "שנגח", "שור", "שוה", "מאתים", "ואין", "הנבילה", "יפה", "כלום", "אמר", "ר\"מ", "על", "זה", "נאמר", "(שמות", "כא,", "לה)", "ומכרו", "את", "השור", "החי", "וחצו", "את", "כספו"]

abbrev share (liveValue owners : Nat) : Nat := liveValue / owners
abbrev divided (live carcass : Nat) : Nat := live + carcass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 2 = ["אמר", "ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["שור", "שוה", "מאתים", "שנגח", "שור", "שוה", "מאתים"]) ∧
    (share 200 2 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 4 = ["ואין", "הנבילה", "יפה", "כלום"]) ∧
    (c = 0 → divided 200 c = 200) := by
  refine ⟨by decide, ?_⟩
  unfold divided
  omega

end Talmud.GoringOxesOfTwoHundred
