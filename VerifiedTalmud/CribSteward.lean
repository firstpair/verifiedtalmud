import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 131b:7. Hanilai bar Idi in Shmuel's name extends stewardship even to an infant. Compare the joint disposition in 131b:8.
MODEL: Equal portions, accounting only for the direct gift to an outsider. The remaining fund includes the son's ordinary inheritance.
-/
namespace Talmud.CribSteward
open Catalog

def estatePool (report : Person) (joint : Bool) (half : Nat) :=
  if report = «rav-hanilai-b-idi» ∧ joint then half else 2*half

def attribution7 : List String := ["איתמר", "רב", "חנילאי", "בר", "אידי", "אמר", "שמואל", "אפילו", "בנו", "קטן", "המוטל", "בעריסה"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution7.drop 5).take 2 = ["אמר", "שמואל"]) else
  false

theorem difference (h : Nat) :
    estatePool «rav-hanilai-b-idi» false h -
      estatePool «rav-hanilai-b-idi» true h = h := by
  simp [estatePool]; omega

theorem siblings (h n k : Nat) (hs : 1 ≤ k) (hn : 2 ≤ n)
    (split : estatePool «rav-hanilai-b-idi» true h = n*k) :
    2*k ≤ h ∧ k < h := by
  have e := Nat.mul_le_mul_right k hn
  simp [estatePool] at split; omega

theorem alone (h n k : Nat) (hn : 2 ≤ n)
    (split : estatePool «rav-hanilai-b-idi» false h = n*k) : (participant «shmuel-(amora)» = true) ∧
    (k ≤ h) := by
  refine ⟨by decide, ?_⟩
  have e := Nat.mul_le_mul_right k hn
  simp [estatePool] at split; omega

end Talmud.CribSteward
