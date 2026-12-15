import VerifiedTalmud.Catalog
/-! 18a:15–16. The flags mark impurity of a woman and a case decided by the majority. The list covers only a woman’s impurity; impurity in general is not included however it is decided. Rabbi Yehoshua ben Levi’s pregnant woman who crossed a river is a woman’s impurity decided by the majority, so the model puts it in the list’s scope, which is why it is raised as a difficulty. -/
namespace Talmud.WomansImpurityAndTheRiver
open Catalog

def paragraph15 : List String := ["טומאה", "דאשה", "קאמרינן", "טומאה", "בעלמא", "לא", "קאמרינן"]
def paragraph16 : List String := ["והאיכא", "הא", "דאמר", "רבי", "יהושע", "בן", "לוי", "עברה", "בנהר"]

def words : List String := paragraph15 ++ paragraph16
abbrev inRabbiYohanansList (womansImpurity majorityCase : Bool) : Bool := womansImpurity && majorityCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 10).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 0).take 3 = ["טומאה", "דאשה", "קאמרינן"]) ∧
    (inRabbiYohanansList false m = false ∧ inRabbiYohanansList true true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 14).take 2 = ["עברה", "בנהר"]) ∧
    (inRabbiYohanansList true true = true ∧ inRabbiYohanansList w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WomansImpurityAndTheRiver
