import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GriefException
open Catalog
set_option autoImplicit false

def exempt (p : Person) (d a : Prop) := p=«rav» ∧ (d ∧ a)

def attribution6 : List String := ["ואמר", "רבי", "אבא", "בר", "זבדא", "אמר", "רב", "אבל", "חייב", "בסוכה", "פשיטא", "מהו", "דתימא", "הואיל", "וא\"ר", "אבא", "בר", "זבדא", "אמר", "רב", "מצטער", "פטור", "מן", "הסוכה", "האי", "נמי", "מצטער", "הוא", "קמשמע", "לן", "ה\"מ", "צערא", "דממילא", "אבל", "הכא", "איהו", "הוא", "דקא", "מצטער", "נפשיה", "איבעי", "ליה", "ליתובי", "דעתיה"]

def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((attribution6.drop 0).take 5 = ["ואמר", "רבי", "אבא", "בר", "זבדא"]) else
  false

theorem mourner (d a : Prop) : (participant «rebbi-abba-b-zavida» = true) ∧
    ((d ∧ ¬exempt «rav» d a) ↔ d ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold exempt at *
  grind

theorem separate (d a : Prop) (h : exempt «rav» d a) (x : Prop) (b : ¬exempt «rav» d x) : (participant «rebbi-abba-b-zavida» = true) ∧
    (a ∧ ¬x ∧ d) := by
  refine ⟨by decide, ?_⟩
  unfold exempt at *
  grind

end Talmud.GriefException
