import VerifiedTalmud.Catalog
/-! 53b:6. The flags mark that Todos was a great scholar and that he was a powerful, violent man. The first side of the dilemma: in deference to his Torah. The second side: he was a man of fists whom they could not punish. Either reason spares him; with neither, the Sages would have ostracized him. -/
namespace Talmud.TodosOfRomeGreatOrPowerful
open Catalog

def words : List String := ["איבעיא", "להו", "תודוס", "איש", "רומי", "גברא", "רבה", "הוה", "או", "בעל", "אגרופין", "הוה"]

abbrev spared (greatScholar powerful : Bool) : Bool := greatScholar || powerful

def inPassage (p : Person) : Bool :=
  if p = «todos» then decide ((words.drop 2).take 1 = ["תודוס"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «todos» = true ∧
     (words.drop 5).take 3 = ["גברא", "רבה", "הוה"]) ∧
    (spared true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    (inPassage «todos» = true ∧
     (words.drop 8).take 4 = ["או", "בעל", "אגרופין", "הוה"]) ∧
    (spared false true = true ∧ spared false false = false ∧ spared g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TodosOfRomeGreatOrPowerful
