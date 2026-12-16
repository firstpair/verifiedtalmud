import VerifiedTalmud.Catalog
/-! 106a:13. The report continues on 106b. In the first field personal recitation after washing interrupts. Hearing another person avoids this concern. The second field removes the counterexample reported by Rav Yitzḥak bar Shmuel bar Marta. Rav himself recited kiddush over bread after washing. No conclusion about wine follows here. -/
namespace Talmud.BerunasReportAndRavsPractice
open Catalog

def words : List String := ["אמר", "רב", "ברונא", "אמר", "רב"]

abbrev interruption213 (washed self bread : Bool) := (washed && self, washed && self && !bread)

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 1).take 2 = ["רב", "ברונא"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["רב"]) else
  false

theorem textualCase (s b : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "ברונא", "אמר", "רב"]) ∧
    ((interruption213 true s b).1 = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "ברונא", "אמר", "רב"]) ∧
    (interruption213 true true true = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BerunasReportAndRavsPractice
