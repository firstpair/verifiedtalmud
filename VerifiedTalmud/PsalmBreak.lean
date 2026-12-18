import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PsalmBreak
open Catalog
set_option autoImplicit false

def lineEvidence (p : Person) (b s : Prop) := p=«rav» ∧ (b → s)

def attribution4 : List String := ["איבעיא", "להו", "הללויה", "לרב", "מאי", "ת\"ש", "דאמר", "רב", "חזינא", "תילי", "דבי", "חביבא", "דכתיב", "בהו", "הללו", "בחד", "גיסא", "ויה", "בחד", "גיסא"]
def attribution5 : List String := ["ופליגא", "דריב\"ל", "דאמר", "ריב\"ל", "מאי", "הללויה", "הללוהו", "בהלולים", "הרבה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution4.drop 10).take 2 = ["דבי", "חביבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution5.drop 3).take 1 = ["ריב\"ל"]) else
  false

theorem separation (b s : Prop) (x : lineEvidence «rav» b s) (h : b) : (participant «rabbi-chiyya» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (s ∧ ¬ lineEvidence «rav» b (¬s)) := by
  refine ⟨by decide, ?_⟩
  unfold lineEvidence at *
  grind

theorem converse (s : Prop) : (participant «rabbi-chiyya» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (lineEvidence «rav» False s ∧ (¬ lineEvidence «rav» True s ↔ ¬s)) := by
  refine ⟨by decide, ?_⟩
  unfold lineEvidence at *
  grind

end Talmud.PsalmBreak
