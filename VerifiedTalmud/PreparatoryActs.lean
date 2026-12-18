import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PreparatoryActs
open Catalog
set_option autoImplicit false

def ruling (p : Person) (a b c : Prop) := p=«rav» ∧ (a → ¬b) ∧ (a → ¬c)

def attribution14 : List String := ["כלל", "אמר", "ר\"ע", "וכו':", "אמר", "רב", "יהודה", "אמר", "רב", "הלכה", "כר\"ע"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution14.drop 1).take 2 = ["אמר", "ר\"ע"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution14.drop 5).take 2 = ["רב", "יהודה"]) else
  false

theorem possible (a : Prop) : (participant «rabbi-akiva» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (ruling «rav» a True False ∧ ruling «rav» a False True ↔ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold ruling at *
  grind

theorem needed (a b c : Prop) (x : a) : (participant «rabbi-akiva» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    (ruling «rav» a b c ↔ ¬b ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold ruling at *
  grind

end Talmud.PreparatoryActs
