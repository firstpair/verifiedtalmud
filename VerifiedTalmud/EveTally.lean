import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EveTally
open Catalog
set_option autoImplicit false

def reckoning (p : Person) (a b c : Nat) := p=«eve» ∧ (7+a+b+c=10 ∧ 0<a ∧ 0<b ∧ 0<c)

def attribution20 : List String := ["איני", "והאמר", "רב", "יצחק", "בר", "אבדימי", "עשר", "קללות", "נתקללה", "חוה", "דכתיב"]
def attribution24 : List String := ["הני", "שבע", "הווין", "כי", "אתא", "רב", "דימי", "אמר", "עטופה", "כאבל", "ומנודה", "מכל", "אדם", "וחבושה", "בבית", "האסורין"]

def participant (p : Person) : Bool :=
  if p = «rav-yitzhak-b-avudimi» then decide ((attribution20.drop 2).take 4 = ["רב", "יצחק", "בר", "אבדימי"]) else
  if p = «rav-dimi» then decide ((attribution24.drop 5).take 2 = ["רב", "דימי"]) else
  false

theorem complete (a b c : Nat) (h : reckoning «eve» a b c) : (participant «rav-yitzhak-b-avudimi» = true ∧
     participant «rav-dimi» = true) ∧
    (a=1 ∧ b=1 ∧ c=1) := by
  refine ⟨by decide, ?_⟩
  unfold reckoning at *
  grind

theorem leaveOut (a b c : Nat) (h : reckoning «eve» a b c) : (participant «rav-yitzhak-b-avudimi» = true ∧
     participant «rav-dimi» = true) ∧
    (7+a+b<10 ∧ 7+a+c<10 ∧ 7+b+c<10) := by
  refine ⟨by decide, ?_⟩
  unfold reckoning at *
  grind

end Talmud.EveTally
