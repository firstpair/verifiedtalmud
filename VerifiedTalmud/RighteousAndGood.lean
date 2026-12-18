import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RighteousAndGood
open Catalog
set_option autoImplicit false

def distinction (p : Person) (h g r w : Prop) := p=«rava» ∧ ((r ↔ h ∧ g) ∧ (w ↔ ¬h ∧ ¬g))

def attribution8 : List String := ["אמר", "רבא", "רב", "אידי", "אסברא", "לי", "(ישעיהו", "ג,", "י)", "אמרו", "צדיק", "כי", "טוב", "כי", "פרי", "מעלליהם", "יאכלו", "וכי", "יש", "צדיק", "טוב", "ויש", "צדיק", "שאינו", "טוב", "אלא", "טוב", "לשמים", "ולבריות", "זהו", "צדיק", "טוב", "טוב", "לשמים", "ורע", "לבריות", "זהו", "צדיק", "שאינו", "טוב"]

def participant (p : Person) : Bool :=
  if p = «rav-idi-kiddushin-40a» then decide ((attribution8.drop 2).take 2 = ["רב", "אידי"]) else
  if p = «isaiah» then decide ((attribution8.drop 6).take 1 = ["(ישעיהו"]) else
  false

theorem mixed (h g r w : Prop) (x : distinction «rava» h g r w) : (participant «rav-idi-kiddushin-40a» = true ∧
     participant «isaiah» = true) ∧
    ((¬r ∧ ¬w ↔ h≠g)) := by
  refine ⟨by decide, ?_⟩
  unfold distinction at *
  grind

theorem opposites (h g r w : Prop) (x : distinction «rava» h g r w) : (participant «rav-idi-kiddushin-40a» = true ∧
     participant «isaiah» = true) ∧
    (¬(r ∧ w) ∧ ((r ∨ w) ↔ (h ↔ g))) := by
  refine ⟨by decide, ?_⟩
  unfold distinction at *
  grind

end Talmud.RighteousAndGood
