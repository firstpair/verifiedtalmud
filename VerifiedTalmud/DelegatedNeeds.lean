import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DelegatedNeeds
open Catalog
set_option autoImplicit false

def covers (p : Person) (n d g : Prop) := p=«rav-ulla-b-rav-ilai» ∧ (n ∧ ¬d ∧ g)

def attribution7 : List String := ["כדרב", "עולא", "בריה", "דרב", "עילאי", "דאמר", "כל", "צרכי", "חולה", "נעשין", "ע\"י", "ארמאי", "בשבת", "וכדרב", "המנונא", "דאמר", "רב", "המנונא", "דבר", "שאין", "בו", "סכנה", "אומר", "לנכרי", "ועושה"]

def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((attribution7.drop 15).take 3 = ["דאמר", "רב", "המנונא"]) else
  false

theorem limited (n d g : Prop) (x : covers «rav-ulla-b-rav-ilai» n d g) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (n ∧ ¬covers «rav-ulla-b-rav-ilai» n d False ∧ ¬covers «rav-ulla-b-rav-ilai» n True g) := by
  refine ⟨by decide, ?_⟩
  unfold covers at *
  grind

theorem comparison (a b d g : Prop) : (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    ((covers «rav-ulla-b-rav-ilai» a d g ∧ ¬covers «rav-ulla-b-rav-ilai» b d g) ↔ a ∧ ¬b ∧ ¬d ∧ g) := by
  refine ⟨by decide, ?_⟩
  unfold covers at *
  grind

end Talmud.DelegatedNeeds
