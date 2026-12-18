import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MoonPractices
open Catalog
set_option autoImplicit false

def formal (p : Person) (t : Prop) := p=«peleimu» ∧ ¬t ∨ p=«shmuel-(amora)» ∧ t

def attribution15 : List String := ["ר\"א", "[בר\"ש]", "אומר", "בין", "כך", "ובין", "כך", "אין", "מקדשין", "אותו", "שנאמר", "(ויקרא", "כה,", "י)", "וקדשתם", "את", "שנת", "החמשים", "שנים", "אתה", "מקדש", "ואי", "אתה", "מקדש", "חדשים", "א\"ר", "יהודה", "אמר", "שמואל", "הלכה", "כר'", "אלעזר", "בר'", "צדוק"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution15.drop 26).take 3 = ["יהודה", "אמר", "שמואל"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((attribution15.drop 0).take 2 = ["ר\"א", "[בר\"ש]"]) else
  false

theorem opposite (t : Prop) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-elazar-b-shimon» = true) ∧
    ((formal «peleimu» t ↔ ¬formal «shmuel-(amora)» t) ∧ (formal «shmuel-(amora)» t ↔ t)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «peleimu» ≠ «shmuel-(amora)» := by decide
  unfold formal at *
  grind

theorem compare (t u : Prop) (h : formal «shmuel-(amora)» t) (y : formal «peleimu» u) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-elazar-b-shimon» = true) ∧
    (¬(t ↔ u) ∧ ¬formal «shmuel-(amora)» u) := by
  refine ⟨by decide, ?_⟩
  have distinct : «peleimu» ≠ «shmuel-(amora)» := by decide
  unfold formal at *
  grind

end Talmud.MoonPractices
