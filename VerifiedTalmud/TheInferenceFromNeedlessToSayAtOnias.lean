import VerifiedTalmud.Catalog
/-! 109b:9. Model the inference that the prior disqualification and the explicit idolatry case differ in grounds. Onias names the temple. This is the inference from the wording before the competing traditions. Hold the prior disqualification fixed and compare the two possible classifications of the temple. Only the proposed contrast discriminates between them. -/
namespace Talmud.TheInferenceFromNeedlessToSayAtOnias
open Catalog

def words : List String := ["ואין", "צריך", "לומר", "דבר", "אחר", "[וכו']:", "מדקאמר", "אין", "צריך", "לומר", "דבר", "אחר", "מכלל", "דבית", "חוניו", "לאו", "עבודת", "כוכבים", "הוא"]

abbrev contrast1529 (disqualified idolatrous : Bool) := disqualified && !idolatrous

def inPassage (p : Person) : Bool :=
  if p = «חוניו» then decide ((words.drop 14).take 1 = ["חוניו"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «חוניו» = true ∧
     (words.drop 6).take 6 = ["מדקאמר", "אין", "צריך", "לומר", "דבר", "אחר"] ∧
     (words.drop 12).take 7 = ["מכלל", "דבית", "חוניו", "לאו", "עבודת", "כוכבים", "הוא"]) ∧
    (contrast1529 true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (d : Bool) :
    (inPassage «חוניו» = true ∧
     (words.drop 0).take 5 = ["ואין", "צריך", "לומר", "דבר", "אחר"] ∧
     (words.drop 12).take 7 = ["מכלל", "דבית", "חוניו", "לאו", "עבודת", "כוכבים", "הוא"]) ∧
    (contrast1529 d true ≠ contrast1529 d false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheInferenceFromNeedlessToSayAtOnias
