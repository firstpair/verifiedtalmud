import VerifiedTalmud.Catalog
/-! 3:7:7,9. Compare the ordinary case in the Land with the rule abroad for two kinds of mixtures. Exclude the exceptional towns and any question of penalties. Check the repeated decisions in the source language. -/
namespace Talmud.SeedsAbroad
open Catalog

def lenient : List String := ["הָא", "בְכִלְאֵי", "זְרָעִים", "מוּתָּר."]
def strict : List String := ["הָא", "בְכִלְאֵי", "זְרָעִים", "אָסוּר."]
def laterS : List String := ["הָא", "כִּלְאֵי", "זְרָעִים", "מוּתָּר."]
def laterY : List String := ["הָא", "בְּכִלְאֵי", "זְרָעִים", "אָסוּר."]

def forbidden (p : Person) (abroad vineyard : Prop) :=
  ¬abroad ∨ vineyard ∨ p = «rabbi-yochanan-b-napacha»
theorem locus (a v : Prop) : (forbidden «rabbi-yochanan-b-napacha» a v ∧ ¬forbidden «shmuel-(amora)» a v) ↔ a ∧ ¬v := by
  classical
  simp [forbidden, show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide]
theorem same (a v : Prop) : (forbidden «shmuel-(amora)» a v ↔ forbidden «rabbi-yochanan-b-napacha» a v) ↔ (¬a ∨ v) := by
  simp [forbidden, show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide]
def ending (p : Person) := if p = «shmuel-(amora)» then lenient else strict
theorem consistent : (ending «shmuel-(amora)»).getLast? = laterS.getLast? ∧
    (ending «rabbi-yochanan-b-napacha»).getLast? = laterY.getLast? ∧ laterS.getLast? ≠ laterY.getLast? := by decide

end Talmud.SeedsAbroad
