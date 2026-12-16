import VerifiedTalmud.Catalog
/-! 126a:1. On 125b Rabbi Abba introduces Rav Kahana’s explanation of the Rabbis. With readiness fixed, being tied makes no difference on this reading. Even the tied case requires preparation. The next paragraph proposes a different reading, so this conclusion is local to the first explanation. -/
namespace Talmud.PreparationOfTheWindowShutter
open Catalog

def words : List String := ["בין", "קשור", "בין", "שאינו", "קשור", "והוא", "שמתוקן"]

abbrev shutter878 (prepared _tied : Bool) := prepared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 5 = ["בין", "קשור", "בין", "שאינו", "קשור"]) else
  false

theorem textualCase (prepared : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 0).take 5 = ["בין", "קשור", "בין", "שאינו", "קשור"]) ∧
    (shutter878 prepared true = shutter878 prepared false) := by
  refine ⟨by decide, ?_⟩
  cases prepared <;> decide

theorem consequence (tied : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 5).take 2 = ["והוא", "שמתוקן"]) ∧
    (shutter878 false tied = false ∧ shutter878 true false = true) := by
  refine ⟨by decide, ?_⟩
  cases tied <;> decide

end Talmud.PreparationOfTheWindowShutter
