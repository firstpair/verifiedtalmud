import VerifiedTalmud.Catalog
/-! 127b:2–3. The flags mark that he holds like the Rabbis and that he holds like Rabbi Yehuda. A definite ruling needs exactly one of them. He is uncertain whether the halakha follows Rabbi Yehuda (bar Ilai) or the Rabbis, so neither view is settled for him. -/
namespace Talmud.ShmuelUncertainAboutTheFirstborn
open Catalog

def paragraph2 : List String := ["מה", "נפשך", "אי", "כרבנן", "סבירא", "ליה", "לישלח", "להו", "כרבנן", "אי", "כרבי", "יהודה", "סבירא", "ליה", "לישלח", "להו", "כרבי", "יהודה"]
def paragraph3 : List String := ["מספקא", "ליה", "אי", "כרבי", "יהודה", "אי", "כרבנן"]

def words : List String := paragraph2 ++ paragraph3
abbrev decided (rabbis yehuda : Bool) : Bool := rabbis != yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (r y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 7 = ["אי", "כרבנן", "סבירא", "ליה", "לישלח", "להו", "כרבנן"]) ∧
    (decided r y = true ↔ r ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 7 = ["מספקא", "ליה", "אי", "כרבי", "יהודה", "אי", "כרבנן"]) ∧
    (decided false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelUncertainAboutTheFirstborn
