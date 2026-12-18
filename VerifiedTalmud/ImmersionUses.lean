import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ImmersionUses
open Catalog
set_option autoImplicit false

def report (p : Person) (h t : Prop) := p=«rav» ∧ h ∧ ¬t ∨ p=«rabbi-yochanan-b-napacha» ∧ ¬h ∧ ¬t

def attribution18 : List String := ["אתמר", "נדה", "שנאנסה", "וטבלה", "אמר", "רב", "יהודה", "אמר", "רב", "טהורה", "לביתה", "ואסורה", "לאכול", "בתרומה", "ור'", "יוחנן", "אמר", "אף", "לביתה", "לא", "טהרה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution18.drop 5).take 2 = ["רב", "יהודה"]) else
  false

theorem common (h t : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((report «rav» h t ∨ report «rabbi-yochanan-b-napacha» h t) ↔ ¬t) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold report at *
  grind

theorem identify (p : Person) (h t : Prop) (a : report p h t) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    ((p=«rav» ↔ h) ∧ (p=«rabbi-yochanan-b-napacha» ↔ ¬h)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rav» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold report at *
  grind

end Talmud.ImmersionUses
