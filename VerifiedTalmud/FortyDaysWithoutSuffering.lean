import VerifiedTalmud.Catalog
/-! 16b:24. Count consecutive days without suffering, in the teaching of the school of Rabbi Yishmael. The threshold is forty days. -/
namespace Talmud.FortyDaysWithoutSuffering
open Catalog

def words : List String := ["וכל", "כך", "למה", "דתניא", "דבי", "רבי", "ישמעאל", "כל", "שעברו", "עליו", "ארבעים", "יום", "בלא", "יסורין", "קיבל", "עולמו", "במערבא", "אמרי"]

def received (days : Nat) := 40 ≤ days

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (d k : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 9 = ["כל", "שעברו", "עליו", "ארבעים", "יום", "בלא", "יסורין", "קיבל", "עולמו"]) ∧
    (received d → received (d + k)) := by
  refine ⟨by decide, ?_⟩
  unfold received
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 2 = ["ארבעים", "יום"]) ∧
    (¬ received d ↔ d < 40) := by
  refine ⟨by decide, ?_⟩
  unfold received
  omega

end Talmud.FortyDaysWithoutSuffering
