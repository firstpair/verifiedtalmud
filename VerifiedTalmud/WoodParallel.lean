import VerifiedTalmud.Catalog
import VerifiedTalmud.WoodGifts
/-! Taanit 26a:11–13 against Jerusalem Talmud Taanit 4:4:1.
Encode the selected entries independently as a list of day and house pairs.
The mapping of differently written names is editorial. Token equality is
checked separately from agreement of the dates. -/
namespace Talmud.WoodParallel
open Catalog

def east : List String := ["בשבעה", "בו", "בני", "יונדב", "בן", "רכב"]
def west : List String := ["בְּשִׁבְעָה", "בוֹ", "בְּנֵי", "יוֹנָדָב", "בֶּן", "רֵכָב."]

def turns : List (Nat × Person) := [(7,«jonadab-the-son-of-rechab»),(10,«senaah-b-benjamin»),(20,«pahat-moab»)]
theorem dates (d : Nat) (p : Person) : (d,p) ∈ turns ↔ WoodGifts.duty p d := by
  simp [turns, WoodGifts.duty]
  grind
theorem agreement (d : Nat) : (d,«jonadab-the-son-of-rechab») ∈ turns ↔ d = 7 := by
  simp [turns,show «jonadab-the-son-of-rechab» ≠ «senaah-b-benjamin» by decide,show «jonadab-the-son-of-rechab» ≠ «pahat-moab» by decide]
theorem nextTurn (a b : Nat) (h : (a,«jonadab-the-son-of-rechab») ∈ turns) (g : (b,«senaah-b-benjamin») ∈ turns) :
    b = a + 3 ∧ ¬∃ d p, (d,p) ∈ turns ∧ a < d ∧ d < b := by
  have : «senaah-b-benjamin» ≠ «jonadab-the-son-of-rechab» := by decide
  have : «senaah-b-benjamin» ≠ «pahat-moab» := by decide
  rw [agreement] at h
  simp [turns] at g ⊢
  grind
theorem written (h : (7,«jonadab-the-son-of-rechab») ∈ turns) :
    east.length = west.length ∧ east ≠ west ∧ WoodGifts.duty «jonadab-the-son-of-rechab» 7 :=
  ⟨by decide,by decide,(dates _ _).mp h⟩

end Talmud.WoodParallel
