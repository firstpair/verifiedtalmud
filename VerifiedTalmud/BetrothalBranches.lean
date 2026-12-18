import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BetrothalBranches
open Catalog
set_option autoImplicit false

def routes (p : Person) (m f s : Prop) := p=«shimon-bar-yochai» ∧ ((m → s) ∧ (¬m → f))

def attribution5 : List String := ["אמר", "ליה", "אביי", "ולא", "שני", "לך", "בין", "זיקת", "יבם", "אחד", "לזיקת", "שני", "יבמים", "דלמא", "כי", "אר\"ש", "זיקה", "ככנוסה", "דמיא", "ביבם", "אחד", "אבל", "בשני", "יבמין", "לא"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution5.drop 0).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem unconditional (m f s : Prop) (h : routes «shimon-bar-yochai» m f s) : (participant «abaye» = true) ∧
    (f ∨ s) := by
  refine ⟨by decide, ?_⟩
  unfold routes at *
  grind

theorem insufficient (f s : Prop) : (participant «abaye» = true) ∧
    ((routes «shimon-bar-yochai» True f s ∧ routes «shimon-bar-yochai» False f s) ↔ f ∧ s) := by
  refine ⟨by decide, ?_⟩
  unfold routes at *
  grind

end Talmud.BetrothalBranches
