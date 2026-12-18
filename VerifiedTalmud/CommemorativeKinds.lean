import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 114b:10. Rav Yosef requires two kinds of meat for the two commemorations, unlike the fish and egg example.
MODEL: Count distinct kinds, with each additional kind counted once. Compare the meat condition with a bare two-food count.
-/
namespace Talmud.CommemorativeKinds
open Catalog

def test (v : Person) (meat other : Nat) := v=«rav-yosef-b-chiyya» ∧ 2≤meat ∧ 2≤meat+other

def attribution10 : List String := ["חזקיה", "אמר", "אפי'", "דג", "וביצה", "שעליו", "רב", "יוסף", "אמר", "צריך", "שני", "מיני", "בשר", "אחד", "זכר", "לפסח", "וא'", "זכר", "לחגיגה", "רבינא", "אמר", "אפילו", "גרמא", "ובישולא"]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution10.drop 0).take 1 = ["חזקיה"]) else
  if p = «ravina-unspecified» then decide ((attribution10.drop 19).take 1 = ["רבינא"]) else
  false

theorem shortfall (m o : Nat) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «ravina-unspecified» = true) ∧
    (2≤m+o ∧ ¬test «rav-yosef-b-chiyya» m o ↔ (m=0 ∧ 2≤o) ∨ (m=1 ∧ 1≤o)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem replaceKinds (m o x : Nat) (_h : x≤o) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «ravina-unspecified» = true) ∧
    (test «rav-yosef-b-chiyya» (m+x) (o-x) ↔ 2-m≤x) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.CommemorativeKinds
