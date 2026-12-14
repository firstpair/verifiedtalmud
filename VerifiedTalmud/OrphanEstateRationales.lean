import VerifiedTalmud.Catalog

namespace Talmud.OrphanEstateRationales
open Catalog

/- SOURCE: Arakhin 22a:21–23.
MODELING: Model just the two reported exceptions. Compare the support reading with Amemar's broader rationale for collection of a marriage contract. -/

def support (p : Person) (interest : Prop) (contract : Prop) (widow : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (interest ∨ contract ∧ widow)

def appeal (p : Person) (interest : Prop) (contract : Prop) := p=«amemar» ∧ (interest ∨ contract)

theorem divorceCase (interest : Prop) (contract : Prop) (widow : Prop) : appeal «amemar» interest contract ∧ ¬support «rabbi-yochanan-b-napacha» interest contract widow ↔ contract ∧ ¬widow ∧ ¬interest := by
  unfold support appeal at *
  grind

theorem independentInterest (interest : Prop) (contract : Prop) (widow : Prop) : contract → ¬support «rabbi-yochanan-b-napacha» interest contract widow → ¬widow ∧ support «rabbi-yochanan-b-napacha» True contract widow ∧ appeal «amemar» True contract := by
  unfold support appeal at *
  grind

end Talmud.OrphanEstateRationales
