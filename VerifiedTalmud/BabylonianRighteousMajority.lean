import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 92a:19-20. Abaye locates most of the Babylonian group in one synagogue.
MODEL: Read most as a strict majority of the fifteen in Babylonia. Partition the forty-five into the thirty in the Land and the two local groups.
-/
namespace Talmud.BabylonianRighteousMajority
open Catalog

def test (v : Person) (x y : Nat) := v=«abaye» ∧ (30+x+y=45 ∧ x>y)

def attribution19 : List String := ["חומר", "שעורים", "ולתך", "שעורים", "אלו", "מ\"ה", "צדיקים", "שהעולם", "מתקיים", "בהם", "ואיני", "יודע", "אם", "שלשים", "כאן", "וט\"ו", "בארץ", "ישראל", "ואם", "שלשים", "בארץ", "ישראל", "וט\"ו", "כאן", "כשהוא", "אומר", "(זכריה", "יא,", "יג)", "ואקחה", "שלשים", "הכסף", "ואשליך", "אותו", "בית", "ה'", "אל", "היוצר", "הוי", "אומר", "שלשים", "בארץ", "ישראל", "וט\"ו", "כאן"]

def participant (p : Person) : Bool :=
  if p = «zechariah» then decide ((attribution19.drop 26).take 1 = ["(זכריה"]) else
  false

theorem criterion (x : Nat) :
    (participant «zechariah» = true) ∧
    (test «abaye» x (15-x) ↔ 8≤x ∧ x≤15) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (q : test «abaye» x y) :
    (participant «zechariah» = true) ∧
    (x-y=2*(7-y)+1 ∧ x<30+y) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BabylonianRighteousMajority
