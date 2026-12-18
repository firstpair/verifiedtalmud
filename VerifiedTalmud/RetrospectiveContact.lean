import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RetrospectiveContact
open Catalog
set_option autoImplicit false

def affected (p : Person) (a : Prop) := p=«rav» ∨ a

def attribution11 : List String := ["ומודים", "חכמים", "לרבי", "עקיבא", "ברואה", "כתם", "אמר", "רב", "למפרע", "ורבי", "מאיר", "היא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution11.drop 2).take 2 = ["לרבי", "עקיבא"]) else
  if p = «rabbi-meir» then decide ((attribution11.drop 9).take 2 = ["ורבי", "מאיר"]) else
  false

theorem interval (a : Prop) : (participant «rabbi-akiva» = true ∧
     participant «rabbi-meir» = true) ∧
    ((affected «rav» a ∧ ¬affected «shmuel-(amora)» a) ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold affected at *
  grind

theorem shared (a : Prop) (h : affected «shmuel-(amora)» a) : (participant «rabbi-akiva» = true ∧
     participant «rabbi-meir» = true) ∧
    (affected «rav» a ∧ ¬affected «shmuel-(amora)» (¬a)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold affected at *
  grind

end Talmud.RetrospectiveContact
