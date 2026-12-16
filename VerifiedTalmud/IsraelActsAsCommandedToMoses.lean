import VerifiedTalmud.Catalog
/-! 43a:1. The plural subject precedes the action. Moses is the object of the command in the second clause of Leviticus 24:23. The comparison word links the completed action to what was commanded. The divine name follows the verb of commanding. -/
namespace Talmud.IsraelActsAsCommandedToMoses
open Catalog

def words : List String := ["(ויקרא", "כד,", "כג)", "ובני", "ישראל", "עשו", "כאשר", "צוה", "ה'", "את", "משה"]

abbrev actors116 := (words.drop 3).take 2
abbrev command116 := words.drop 7

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 10).take 1 = ["משה"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     (words.drop 3).take 8 = ["ובני", "ישראל", "עשו", "כאשר", "צוה", "ה'", "את", "משה"]) ∧
    (actors116 = ["ובני","ישראל"] ∧ words[5]? = some "עשו" ∧ command116.drop 2 = ["את","משה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 5).take 6 = ["עשו", "כאשר", "צוה", "ה'", "את", "משה"]) ∧
    (words[6]? = some "כאשר" ∧ command116.take 2 = ["צוה","ה'"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsraelActsAsCommandedToMoses
