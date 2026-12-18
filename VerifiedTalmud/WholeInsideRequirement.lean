import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WholeInsideRequirement
open Catalog

/- SOURCE: Zevachim 26a:12–13.
MODELING: Apply Shmuel's requirement that all be within. Distinguish a test inspecting only the main portion from the necessary joint condition. Hold all other spatial factors fixed. -/

def whole (p : Person) (main : Prop) (feet : Prop) (passes : Prop) := p=«shmuel-(amora)» ∧ (passes → main ∧ feet)

def partialTest (main : Prop) (passes : Prop) := main → passes

def attribution12 : List String := ["בעא", "מיניה", "אבוה", "דשמואל", "משמואל", "היא", "בפנים", "ורגליה", "בחוץ", "מהו"]

def participant (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((attribution12.drop 2).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem edgeCase (main : Prop) (feet : Prop) (passes : Prop) : (participant «avuha-di-shmuel» = true) ∧
    (whole «shmuel-(amora)» main feet passes → main → ¬feet → ¬passes ∧ ¬partialTest main passes) := by
  refine ⟨by decide, ?_⟩
  unfold whole partialTest at *
  grind

theorem costOfAssumingSufficiency (main : Prop) (feet : Prop) (passes : Prop) : (participant «avuha-di-shmuel» = true) ∧
    (whole «shmuel-(amora)» main feet passes → partialTest main passes → (main → feet) ∧ (¬feet → ¬main)) := by
  refine ⟨by decide, ?_⟩
  unfold whole partialTest at *
  grind

end Talmud.WholeInsideRequirement
