import VerifiedTalmud.Catalog
/-! 10a:5. Entry is necessary for the mouse to bring leaven inside or the traveler to encounter the specified impurity. Contact denotes the further event within. Use the valley dispute explained in the next paragraph. Hold the encounter doubtful in the private domain and vary certainty of entry. -/
namespace Talmud.MouseAndValleyEntry
open Catalog

def words : List String := ["ספק", "על", "ספק", "לא", "על", "היינו", "בקעה", "ובפלוגתא", "דר\"א", "ורבנן"]

abbrev possible (entered contact : Bool) := entered && contact
abbrev stringent (sages certainEntry : Bool) := sages || certainEntry

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 8).take 1 = ["דר\"א"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["ספק", "על", "ספק", "לא", "על", "היינו", "בקעה"]) ∧
    (possible false c = false ∧ possible true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 7).take 3 = ["ובפלוגתא", "דר\"א", "ורבנן"]) ∧
    (stringent false e ≠ stringent true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MouseAndValleyEntry
