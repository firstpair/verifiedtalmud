import VerifiedTalmud.Catalog
/-! 51a:9. The aligned answer gives Rabbi Ami’s explanation concerning Rav Nahman from 51a:7–8. Separate ordinary prohibition from concern about the example set by a distinguished person. The additional concern applies when permitted conduct may be mistaken for a violation. The underlying ordinary rule is held fixed. -/
namespace Talmud.RabbiAmiAndTheExampleOfADistinguishedPerson
open Catalog

def words : List String := ["(הוא)", "סבר.", "אדם", "חשוב", "שאני:"]

abbrev refrain1595 (forbidden distinguished mistaken : Bool) := forbidden || (distinguished && mistaken)
def inPassage (p : Person) : Bool := [«rabbi-ammi»,«rav-nachman-b-yaakov»].contains p

theorem textualCase (d m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 3 = ["אדם", "חשוב", "שאני:"]) ∧
    (refrain1595 false d m = true ↔ d = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases m <;> decide

theorem consequence (f m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 2).take 3 = ["אדם", "חשוב", "שאני:"]) ∧
    (refrain1595 f true m ≠ refrain1595 f false m ↔ f = false ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.RabbiAmiAndTheExampleOfADistinguishedPerson
