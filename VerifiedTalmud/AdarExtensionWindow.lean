import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Rosh Hashanah 7a:13-14. Rav Nahman bar Yitzhak distinguishes the final opportunity to intercalate from an earlier Purim cutoff.
MODEL: Use a common day scale for the last eligible day under each reading. Avoid assumptions about inclusion of Purim itself.
-/
namespace Talmud.AdarExtensionWindow
open Catalog

def test (v : Person) (p a d : Nat) := v=«rav-nahman-b-yitzhak» ∧ (p<d ∧ d≤a)

def attribution13 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "מאי", "עיבורין", "הפסקת", "עיבורין", "דתנן", "הן", "העידו", "שמעברין", "השנה", "כל", "אדר", "שהיו", "אומרים", "עד", "הפורים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution13.drop 10).take 2 = ["הן", "העידו"]) else
  if p = «rabbi-pappeyas» then decide ((attribution13.drop 10).take 2 = ["הן", "העידו"]) else
  false

theorem criterion (p a d k : Nat) (h : test «rav-nahman-b-yitzhak» p a d) :
    (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-pappeyas» = true) ∧
    (test «rav-nahman-b-yitzhak» p a (d+k) ↔ k≤a-d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (p a : Nat) :
    (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-pappeyas» = true) ∧
    ((∃ d : Nat, test «rav-nahman-b-yitzhak» p a d) ↔ p<a) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨d,h⟩
    grind [test]
  · intro h
    exact ⟨a,by grind [test]⟩

end Talmud.AdarExtensionWindow
