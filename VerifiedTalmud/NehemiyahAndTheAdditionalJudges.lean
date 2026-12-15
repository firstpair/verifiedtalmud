import VerifiedTalmud.Catalog
/-! 17b:11. The aligned explanation gives Nehemiyah’s calculation of ten per judge. Rabbi’s count follows on 18a. Use 277 from Sanhedrin 18a:1 as the target, leaving the variant 278 separate. -/
namespace Talmud.NehemiyahAndTheAdditionalJudges
open Catalog

def words : List String := ["ר'", "נחמיה", "אומר", "וכו':", "תניא", "רבי", "אומר"]

abbrev voices := [«rabbi-nehemiyah»,«rabi»]
abbrev population (extra : Nat) := 23 * 10 + extra

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 0).take 2 = ["ר'", "נחמיה"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 3 = ["ר'", "נחמיה", "אומר"] ∧
     (words.drop 4).take 3 = ["תניא", "רבי", "אומר"]) ∧
    (voices.Nodup ∧ population 0 = 230) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 3 = ["תניא", "רבי", "אומר"]) ∧
    (population n = 277 ↔ n = 47) := by
  refine ⟨by decide, ?_⟩
  unfold population
  omega

end Talmud.NehemiyahAndTheAdditionalJudges
