import VerifiedTalmud.Catalog
/-! 44b:13. Formalize the scope of a historical statement about raw vegetables, without asserting a physiological effect. The two conditions record the kind of food and the preceding event mentioned in the text. -/
namespace Talmud.TheFirstMealQualificationOfYitzhak
open Catalog

def words : List String := ["כל", "ירק", "חי", "מוריק", "א\"ר", "יצחק", "בסעודה", "ראשונה", "של", "אחר", "הקזה"]

abbrev scoped55 (raw after : Bool) (meal : Nat) := raw = true ∧ after = true ∧ meal = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 5).take 1 = ["יצחק"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 4 = ["כל", "ירק", "חי", "מוריק"] ∧
     (words.drop 6).take 5 = ["בסעודה", "ראשונה", "של", "אחר", "הקזה"]) ∧
    (scoped55 true true n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  simp [scoped55]

theorem consequence (r a : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 6).take 5 = ["בסעודה", "ראשונה", "של", "אחר", "הקזה"]) ∧
    (scoped55 r a 1 ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

end Talmud.TheFirstMealQualificationOfYitzhak
