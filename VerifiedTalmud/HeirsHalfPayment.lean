import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29b:8-10. Rabbi Yishmael son of Rabbi Yose’s decision leads to half payment before Rabbi Hiyya refuses the balance without reopening the first award.
MODEL: Model a divisible claim of twice a half unit. Compare net payment after both hearings with either single rationale applied throughout, assuming no other evidence.
-/
namespace Talmud.HeirsHalfPayment
open Catalog

def test (v w : Person) (h p r : Nat) := v=«rabbi-yishmael-b-yose» ∧ w=«rabbi-chiyya» ∧ (p=h ∧ r=2*h-p)

def attribution9 : List String := ["אתו", "לקמיה", "דר'", "ישמעאל", "ברבי", "יוסי", "אמר", "להו", "כי", "אמרי'", "אדם", "עשוי", "שלא", "להשביע", "את", "עצמו", "הני", "מילי", "מחיים", "אבל", "לאחר", "מיתה", "לא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution9.drop 4).take 2 = ["ברבי", "יוסי"]) else
  false

theorem criterion (h p r : Nat) (q : test «rabbi-yishmael-b-yose» «rabbi-chiyya» h p r) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    (p=r ∧ p+r=2*h) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-chiyya»] at * <;> grind

theorem boundary (h p r : Nat) (q : test «rabbi-yishmael-b-yose» «rabbi-chiyya» h p r) :
    (participant «rabbi-yose-b-chalafta» = true) ∧
    ((0<p ∧ p<2*h) ↔ h>0) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yishmael-b-yose»,«rabbi-chiyya»] at * <;> grind

end Talmud.HeirsHalfPayment
