import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GomerReading
open Catalog
set_option autoImplicit false

def completion (p : Person) (t r : Nat) (a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ r=0 ∧ 0<t)

def attribution2 : List String := ["דבר", "אחר", "גומר", "אמר", "רבי", "יהודה", "שבקשו", "לגמר", "ממונן", "של", "ישראל", "בימיה", "רבי", "יוחנן", "אמר", "בזזו", "וגמרו", "שנאמר", "(מלכים", "ב", "יג,", "ז)", "כי", "אבדם", "מלך", "ארם", "וישימם", "כעפר", "לדוש"]

def participant (p : Person) : Bool :=
  if p = «gomer-(daughter-of-diblaim)» then decide ((attribution2.drop 2).take 1 = ["גומר"]) else
  false

theorem loss (t r : Nat) (a : Prop) (x : completion «rabbi-yochanan-b-napacha» t r a) : (participant «gomer-(daughter-of-diblaim)» = true) ∧
    (t-r=t ∧ t>r) := by
  refine ⟨by decide, ?_⟩
  unfold completion at *
  grind

theorem counterexample (t : Nat) (h : 0<t) : (participant «gomer-(daughter-of-diblaim)» = true) ∧
    (completion «rabbi-yochanan-b-napacha» t 0 True ∧ ¬completion «rabbi-yochanan-b-napacha» t t True) := by
  refine ⟨by decide, ?_⟩
  unfold completion at *
  grind

end Talmud.GomerReading
