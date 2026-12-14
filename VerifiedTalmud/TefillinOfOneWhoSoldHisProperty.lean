import VerifiedTalmud.Catalog
/-! 24a:6–7. The first flag marks consecration of all his property (the mishna), the second a sale of all of it. Rav Yeimar ruled the tefillin go with a sale too; one might have thought only consecration, done as a mitzva, includes them. One might think a seller does not sell his personal mitzva items; Rav Yeimar’s ruling (1) teaches that a sale of all his property includes the tefillin. -/
namespace Talmud.TefillinOfOneWhoSoldHisProperty
open Catalog

def paragraph6 : List String := ["המקדיש", "את", "נכסיו", "מעלין", "לו", "תפילין:", "ההוא", "גברא", "דזבנינהו", "לנכסיה", "אתא", "לקמיה", "דרב", "יימר", "אמר", "להו", "סליקו", "ליה", "תפילין", "מאי", "קמ\"ל", "מתני׳", "היא", "המקדיש", "נכסיו", "מעלין", "לו", "תפיליו"]
def paragraph7 : List String := ["מהו", "דתימא", "התם", "הוא", "דסבר", "מצוה", "קא", "עבידנא", "אבל", "לענין", "זבוני", "מצוה", "דגופיה", "לא", "זבין", "איניש", "קמ\"ל:"]

def words : List String := paragraph6 ++ paragraph7
abbrev tefillinGo (consecrated sold : Bool) : Bool := consecrated || sold
abbrev ruledBy (p : Person) : Nat := if p = «rav-yeimar» then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yeimar» then decide ((words.drop 12).take 2 = ["דרב", "יימר"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rav-yeimar» = true ∧
     (words.drop 16).take 3 = ["סליקו", "ליה", "תפילין"]) ∧
    (tefillinGo c s = true ↔ (c = true ∨ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-yeimar» = true ∧
     (words.drop 39).take 5 = ["מצוה", "דגופיה", "לא", "זבין", "איניש"]) ∧
    (ruledBy «rav-yeimar» = 1 ∧ tefillinGo false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TefillinOfOneWhoSoldHisProperty
