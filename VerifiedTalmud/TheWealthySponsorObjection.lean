import VerifiedTalmud.Catalog
import VerifiedTalmud.VowerMeans
/-! 17a:19–20. The objection concerns the answer in 17a:17 as the aligned translation specifies. In the existing model v means the sponsor is poor and s means the person undergoing purification is poor. Keep the contrasting reading as an objection. It grants the reduced offering on the poverty of the beneficiary alone. -/
namespace Talmud.TheWealthySponsorObjection
open Catalog

def paragraph19 : List String := ["אבל", "מדירו", "עשיר", "הכי", "נמי", "דמייתי", "בעשירות"]
def paragraph20 : List String := ["א\"כ", "מאי", "אבל", "בקרבנות", "אינו", "כן"]

def words : List String := paragraph19 ++ paragraph20
abbrev reduced1481 (v s : Prop) := Talmud.VowerMeans.offer «rabbi-yitzhak» v s

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 0).take 3 = ["אבל", "מדירו", "עשיר"]) else
  false

theorem textualCase (s : Prop) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 7 = ["אבל", "מדירו", "עשיר", "הכי", "נמי", "דמייתי", "בעשירות"]) ∧
    (¬ reduced1481 False s) := by
  refine ⟨by decide, ?_⟩
  simp [reduced1481,Talmud.VowerMeans.offer]

theorem consequence (v s : Prop) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 6 = ["א\"כ", "מאי", "אבל", "בקרבנות", "אינו", "כן"]) ∧
    (¬ (reduced1481 v s ↔ s) ↔ ¬v ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [reduced1481,Talmud.VowerMeans.offer] <;> grind

end Talmud.TheWealthySponsorObjection
