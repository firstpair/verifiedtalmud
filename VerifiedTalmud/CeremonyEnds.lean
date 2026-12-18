import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CeremonyEnds
open Catalog
set_option autoImplicit false

def reconcile (p : Person) (a b c : Prop) := p=«rabbi-abahu» ∧ (a ∧ ¬c ∧ (a ↔ b))

def attribution3 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "רבי", "שמעון", "בן", "פזי", "אמר", "רבי", "יהושע", "בן", "לוי", "משום", "בר", "קפרא", "מחלוקת", "בתחלה", "אבל", "בסוף", "לדברי", "הכל", "אינה", "מוחלת", "ורבי", "יוחנן", "אמר", "בין", "בזו", "ובין", "בזו", "מחלוקת", "אמר", "רבי", "אבהו", "לדידי", "מיפרשא", "לי", "מיניה", "דרבי", "יוחנן", "דאנא", "ורבי", "יהושע", "בן", "לוי", "לא", "פלגינן", "אהדדי"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((attribution3.drop 2).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((attribution3.drop 5).take 4 = ["רבי", "שמעון", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution3.drop 10).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «bar-kappara» then decide ((attribution3.drop 15).take 2 = ["בר", "קפרא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 25).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem endpoints (a b c : Prop) (x : reconcile «rabbi-abahu» a b c) : (participant «rav-dimi» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((a ↔ b) ∧ ¬(b ↔ c) ∧ ¬reconcile «rabbi-abahu» a b b) := by
  refine ⟨by decide, ?_⟩
  unfold reconcile at *
  grind

theorem shift (a c : Prop) : (participant «rav-dimi» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «bar-kappara» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((reconcile «rabbi-abahu» a True c ∧ ¬reconcile «rabbi-abahu» a False c) ↔ a ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  unfold reconcile at *
  grind

end Talmud.CeremonyEnds
