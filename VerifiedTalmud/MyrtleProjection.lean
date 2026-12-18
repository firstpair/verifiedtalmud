import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 26a:15. Rabbi Yoḥanan as transmitted by Rabbi Parnakh requires the palm spine to project a handbreadth above the myrtle.
MODEL: Measure from a common origin in subdivisions of the handbreadth.
-/
namespace Talmud.MyrtleProjection
open Catalog

def test (v : Person) (unit palm myrtle : Nat) := v=«rabbi-yochanan-b-napacha» ∧ myrtle+unit≤palm

def attribution15 : List String := ["שדרה", "מה", "היא", "דא\"ר", "פרנך", "אמר", "רבי", "יוחנן", "שדרו", "של", "לולב", "צריך", "שיהא", "יוצא", "מן", "ההדס", "טפח", "דופן", "סוכה", "דתניא", "שתים", "כהלכתן", "שלישית", "אפילו", "טפח", "אזוב", "דתני", "רבי", "חייא", "אזוב", "טפח"]

def participant (p : Person) : Bool :=
  if p = «rebbi-parnakh» then decide ((attribution15.drop 3).take 2 = ["דא\"ר", "פרנך"]) else
  if p = «rabbi-chiyya» then decide ((attribution15.drop 27).take 2 = ["רבי", "חייא"]) else
  false

theorem joint (u p a b : Nat) :
    (participant «rebbi-parnakh» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (test «rabbi-yochanan-b-napacha» u p (max a b) ↔ test «rabbi-yochanan-b-napacha» u p a ∧ test «rabbi-yochanan-b-napacha» u p b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem trim (u p m t : Nat) (h : u>0) :
    (participant «rebbi-parnakh» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (test «rabbi-yochanan-b-napacha» u (p-t) m ↔ test «rabbi-yochanan-b-napacha» u p (m+t)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.MyrtleProjection
