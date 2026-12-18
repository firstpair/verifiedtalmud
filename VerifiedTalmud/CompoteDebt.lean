import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CompoteDebt
open Catalog
set_option autoImplicit false

def compotes (t r : Nat) := (t=800 ∧ t+r=1000)

def attribution9 : List String := ["ההוא", "גברא", "דיהב", "עבדא", "לחבריה", "לאגמוריה", "אלפא", "מיני", "לפדי", "אגמריה", "תמני", "מאה", "אזמניה", "לדינא", "לקמיה", "דרבי", "אמר", "רבי", "אבותינו", "אמרו", "נשינו", "טובה", "אנו", "אפילו", "בעינינו", "לא", "ראינו"]

def participant (p : Person) : Bool :=
  if p = «rabi» then decide ((attribution9.drop 14).take 2 = ["לקמיה", "דרבי"]) else
  false

theorem deficit (t r : Nat) (h : compotes t r) : (participant «rabi» = true) ∧
    (r=200 ∧ 4*r=t) := by
  refine ⟨by decide, ?_⟩
  unfold compotes at *
  grind

theorem additional (t r k : Nat) (h : compotes t r) : (participant «rabi» = true) ∧
    ((t+k≥1000 ↔ k≥r) ∧ (k=r → 5*k=1000)) := by
  refine ⟨by decide, ?_⟩
  unfold compotes at *
  grind

end Talmud.CompoteDebt
