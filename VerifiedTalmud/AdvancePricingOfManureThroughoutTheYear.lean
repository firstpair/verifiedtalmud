import VerifiedTalmud.Catalog
/-! 74a:16. Represent the shared all-year wording by equivalent ranges of numbered days. The question precedes Rava’s explanation. Check the closing attribution to keep the following distinction separate. -/
namespace Talmud.AdvancePricingOfManureThroughoutTheYear
open Catalog

def words : List String := ["ופוסק", "עמו", "על", "הזבל", "כל", "ימות", "השנה", "חכמים", "היינו", "תנא", "קמא", "אמר", "רבא"]

abbrev initial (day days : Nat) := 1 ≤ day ∧ day ≤ days
abbrev sages (day days : Nat) := 0 < day ∧ day ≤ days

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 12).take 1 = ["רבא"]) else
  false

theorem textualCase (d n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 7 = ["ופוסק", "עמו", "על", "הזבל", "כל", "ימות", "השנה"] ∧
     (words.drop 7).take 4 = ["חכמים", "היינו", "תנא", "קמא"]) ∧
    (initial d n ↔ sages d n) := by
  refine ⟨by decide, ?_⟩
  unfold initial sages; omega

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["חכמים", "היינו", "תנא", "קמא", "אמר", "רבא"]) ∧
    (words.reverse.take 2 = ["רבא","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdvancePricingOfManureThroughoutTheYear
