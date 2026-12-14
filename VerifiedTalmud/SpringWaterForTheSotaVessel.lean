import VerifiedTalmud.Catalog
/-! 15b:6–7. The first flag says Rabbi Yishmael’s view is followed, the second that the sota’s water is drawn from the basin. The analogy with the leper would require running water; on Rabbi Yishmael’s view, where the basin holds spring water, that is indeed so. Rabbi Yishmael is taken to be Rabbi Yishmael ben Elisha. Rabbi Yoḥanan reports that Rabbi Yishmael says the basin water is spring water, while the Rabbis allow other water; on their view the sota’s water need not be from a spring. -/
namespace Talmud.SpringWaterForTheSotaVessel
open Catalog

def paragraph6 : List String := ["אי", "מה", "להלן", "מים", "חיים", "אף", "כאן", "מים", "חיים"]
def paragraph7 : List String := ["לרבי", "ישמעאל", "הכי", "נמי", "דאמר", "ר'", "יוחנן", "מי", "כיור", "רבי", "ישמעאל", "אומר", "מי", "מעיין", "הן", "וחכ\"א", "משאר", "מימות", "הן"]

def words : List String := paragraph6 ++ paragraph7
abbrev sotaWaterFromSpring (yishmaelView fromBasin : Bool) : Bool := yishmaelView && fromBasin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 18).take 4 = ["רבי", "ישמעאל", "אומר", "מי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 4 = ["דאמר", "ר'", "יוחנן", "מי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["אי", "מה", "להלן", "מים", "חיים", "אף", "כאן", "מים", "חיים"]) ∧
    (sotaWaterFromSpring true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 6 = ["רבי", "ישמעאל", "אומר", "מי", "מעיין", "הן"]) ∧
    (sotaWaterFromSpring false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SpringWaterForTheSotaVessel
