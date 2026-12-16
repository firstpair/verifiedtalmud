import VerifiedTalmud.Catalog
/-! 43a:1. Rabbi Meir includes independent libations. The Sages extend the same classification to those accompanying an animal. Hold the authority fixed and compare only the two kinds of libations. -/
namespace Talmud.IndependentAndAccompanyingLibations
open Catalog

def words : List String := ["ומנחת", "כהנים", "ומנחת", "כהן", "משיח", "והדם", "והנסכים", "הבאין", "בפני", "עצמן", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "אף", "הבאין", "עם", "הבהמה"]

abbrev listed114 (sages accompanying : Bool) := sages || !accompanying

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 11).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 7 = ["והנסכים", "הבאין", "בפני", "עצמן", "דברי", "רבי", "מאיר"] ∧
     (words.drop 13).take 6 = ["וחכמים", "אומרים", "אף", "הבאין", "עם", "הבהמה"]) ∧
    (listed114 false a ≠ listed114 true a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 7).take 3 = ["הבאין", "בפני", "עצמן"] ∧
     (words.drop 15).take 4 = ["אף", "הבאין", "עם", "הבהמה"]) ∧
    (listed114 s false = listed114 s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.IndependentAndAccompanyingLibations
