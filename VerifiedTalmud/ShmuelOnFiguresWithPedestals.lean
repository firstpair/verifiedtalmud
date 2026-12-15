import VerifiedTalmud.Catalog
/-! 41b:1. The objection reads the detached forms as remnants. The model compares that reading with evidence of deliberate design in the answer. Standing on their own pedestals points to independent figures. This rebuts the fragment reading for these examples. -/
namespace Talmud.ShmuelOnFiguresWithPedestals
open Catalog

def words : List String := ["והא", "שברים", "נינהו", "תרגמה", "שמואל", "בעומדין", "על", "בסיסן"]

abbrev fragmentReading (pedestal : Bool) := !pedestal

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 3 = ["והא", "שברים", "נינהו"]) ∧
    (fragmentReading false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 5 = ["תרגמה", "שמואל", "בעומדין", "על", "בסיסן"]) ∧
    (fragmentReading true = false ∧ words.drop 5 = ["בעומדין","על","בסיסן"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelOnFiguresWithPedestals
