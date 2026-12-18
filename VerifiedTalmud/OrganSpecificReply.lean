import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 48a:14. Shmuel confines Rav Mattana’s cited disqualification to the kidney in reply to an objection about the lung.
MODEL: Compare a generalized application of the fluid distinction with its correction for the two organs and fluids mentioned only.
-/
namespace Talmud.OrganSpecificReply
open Catalog

def test (v : Person) (kidney opaqueFluid : Prop) := v=«shmuel-(amora)» ∧ kidney ∧ opaqueFluid ∨ v=«rav-matenah» ∧ opaqueFluid

def attribution14 : List String := ["בעא", "מיניה", "רבה", "בר", "בר", "חנה", "משמואל", "העלתה", "צמחין", "מהו", "א\"ל", "כשרה", "א\"ל", "אף", "אני", "אומר", "כן", "אלא", "שהתלמידים", "מזדנזין", "בדבר", "דאמר", "רב", "מתנא", "מליא", "מוגלא", "טרפה", "מים", "זכים", "כשרה", "אמר", "ליה", "ההיא", "בכוליא", "אתמר"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution14.drop 2).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem criterion (k o : Prop) :
    (participant «rabbah-bar-bar-chanah» = true) ∧
    (test «rav-matenah» k o ∧ ¬test «shmuel-(amora)» k o ↔ ¬k ∧ o) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«rav-matenah»] at * <;> grind

theorem boundary (k : Prop) :
    (participant «rabbah-bar-bar-chanah» = true) ∧
    ((∀ o : Prop, test «shmuel-(amora)» k o ↔ test «rav-matenah» k o) ↔ k) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [test,«shmuel-(amora)»,«rav-matenah»] using h True
  · intro h o
    simp [test,«shmuel-(amora)»,«rav-matenah»,h]

end Talmud.OrganSpecificReply
