import VerifiedTalmud.Catalog
/-! 11b:11. The first flag says the study is of Bible, the second that it is halakhic midrash. Rav Huna requires the blessing for Bible. Study of midrash alone requires no blessing; study that includes Bible does. -/
namespace Talmud.BlessingForBibleNotMidrash
open Catalog

def words : List String := ["אמר", "רב", "הונא", "למקרא", "צריך", "לברך", "ולמדרש", "א\"צ", "לברך"]

abbrev needsBlessing (bible midrash : Bool) : Bool := bible

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 3 = ["למקרא", "צריך", "לברך"]) ∧
    (needsBlessing true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 6).take 3 = ["ולמדרש", "א\"צ", "לברך"]) ∧
    (needsBlessing false true = false ∧ needsBlessing true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingForBibleNotMidrash
