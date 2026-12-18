import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ColdContact
open Catalog
set_option autoImplicit false

def contact (p : Person) (c r k : Prop) := p=«abaye» ∧ ((c → r) ∧ ¬k)

def attribution15 : List String := ["מתני׳", "צורר", "אדם", "בשר", "וגבינה", "במטפחת", "אחת", "ובלבד", "שלא", "יהו", "נוגעין", "זה", "בזה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "שני", "אכסנאין", "אוכלין", "על", "שלחן", "אחד", "זה", "בשר", "וזה", "גבינה", "ואין", "חוששין:"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution15.drop 13).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem rinse (c r k : Prop) (x : contact «abaye» c r k) (y : c) : (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (r ∧ ¬k) := by
  refine ⟨by decide, ?_⟩
  unfold contact at *
  grind

theorem prevent (c r k : Prop) (x : contact «abaye» c r k) (y : ¬r) : (participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (¬c ∧ ¬k) := by
  refine ⟨by decide, ?_⟩
  unfold contact at *
  grind

end Talmud.ColdContact
