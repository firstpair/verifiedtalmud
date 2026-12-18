import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OuterResidentObjection
open Catalog
set_option autoImplicit false

def test (p : Person) (i o : Prop) := p=«rav-yosef-b-chiyya» ∧ ((i → o) ∧ i)

def attribution3 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "ישראל", "ונכרי", "בפנימית", "וישראל", "בחיצונה", "בא", "מעשה", "לפני", "רבי", "ואסר", "ולפני", "ר'", "חייא", "ואסר"]
def attribution4 : List String := ["יתוב", "רבה", "ורב", "יוסף", "בשילהי", "פירקיה", "דרב", "ששת", "ויתיב", "רב", "ששת", "וקאמר", "כמאן", "אמרה", "רב", "לשמעתיה", "כר'", "מאיר", "כרכיש", "רבה", "רישיה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution3.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution3.drop 3).take 3 = ["אמר", "רב", "ישראל"]) else
  if p = «rabi» then decide ((attribution3.drop 12).take 2 = ["לפני", "רבי"]) else
  if p = «rabbi-chiyya» then decide ((attribution3.drop 16).take 2 = ["ר'", "חייא"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution4.drop 0).take 2 = ["יתוב", "רבה"]) else
  if p = «rav-sheshet» then decide ((attribution4.drop 9).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-meir» then decide ((attribution4.drop 16).take 2 = ["כר'", "מאיר"]) else
  false

theorem redundant (i o : Prop) (x : test «rav-yosef-b-chiyya» i o) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rabbi-meir» = true) ∧
    (o ∧ ¬(o ∧ ¬i)) := by
  refine ⟨by decide, ?_⟩
  unfold test at *
  grind

theorem insufficient : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabi» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rabbi-meir» = true) ∧
    (¬(∀ i o : Prop, (i → o) → o → test «rav-yosef-b-chiyya» i o)) := by
  refine ⟨by decide, ?_⟩
  intro h
  have t := h False True (by simp) trivial
  simp [test] at t

end Talmud.OuterResidentObjection
