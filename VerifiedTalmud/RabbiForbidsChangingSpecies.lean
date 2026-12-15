import VerifiedTalmud.Catalog
/-! 108b:7. The flags mark following Rabbi and that the animal became blemished. The Rabbis: he may bring a lamb with its money. Same flags. Rabbi (Yehuda HaNasi) forbids changing the species. -/
namespace Talmud.RabbiForbidsChangingSpecies
open Catalog

def words : List String := ["תדע", "דקתני", "איל", "זה", "עולה", "ונסתאב", "רצה", "יביא", "בדמיו", "כבש", "כבש", "זה", "לעולה", "ונסתאב", "רצה", "יביא", "בדמיו", "איל", "ורבי", "אוסר", "שמע", "מינה:"]

abbrev mayChangeSpecies (followsRabbi blemished : Bool) : Bool := !followsRabbi && blemished

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 18).take 1 = ["ורבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 4 = ["רצה", "יביא", "בדמיו", "כבש"]) ∧
    (mayChangeSpecies false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 18).take 2 = ["ורבי", "אוסר"]) ∧
    (mayChangeSpecies true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.RabbiForbidsChangingSpecies
