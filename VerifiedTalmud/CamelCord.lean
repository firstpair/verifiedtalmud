import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CamelCord
open Catalog

/- SOURCE: Shabbat 54a:20–21.
MODELING: Contrast the practical instruction attributed to Shmuel by Abaye with the teaching from his school. Treat both thresholds as strict. Use arbitrary positive units per handbreadth. -/

def withinLimit (p : Option Person) (scale length : Nat) :=
  length < (if p=some «shmuel-(amora)» then scale else 2*scale)

def attribution21 : List String := ["אמר", "אביי", "השתא", "דאמר", "שמואל", "טפח", "ותנא", "דבי", "שמואל", "טפחיים", "שמואל", "הלכה", "למעשה", "אתא", "לאשמעינן"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution21.drop 1).take 1 = ["אביי"]) else
  false

theorem gap (u n : Nat) : (participant «abaye» = true) ∧
    ((withinLimit none u n ∧ ¬withinLimit (some «shmuel-(amora)») u n) ↔ u≤n ∧ n<2*u) := by
  refine ⟨by decide, ?_⟩
  simp [withinLimit]; omega

theorem shift (u n : Nat) : (participant «abaye» = true) ∧
    ((withinLimit none u (n+u) ∧ ¬withinLimit (some «shmuel-(amora)») u (n+u)) ↔ withinLimit (some «shmuel-(amora)») u n) := by
  refine ⟨by decide, ?_⟩
  simp [withinLimit] <;> omega

end Talmud.CamelCord
