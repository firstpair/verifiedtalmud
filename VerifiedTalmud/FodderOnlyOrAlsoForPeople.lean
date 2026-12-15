import VerifiedTalmud.Catalog
/-! 71b:10. The Gemara grants that Rabbi Yehuda was heard to permit reaping before the omer for animal fodder, and asks whether he was heard to permit it for human food. The first flag marks reaping for animals, the second reaping for people; only the first is attested. If he did, there would be three tannaitic opinions (the first tanna, Rabbi Yehuda, Rabbi Shimon) instead of two. The flag marks Rabbi Yehuda permitting it for people; the count is the number of distinct opinions. -/
namespace Talmud.FodderOnlyOrAlsoForPeople
open Catalog

def words : List String := ["אימר", "דשמעת", "ליה", "לרבי", "יהודה", "לבהמה", "לאדם", "מי", "שמעת", "ליה", "דאם", "כן", "הוו", "להו", "תלתא", "תנאי"]

abbrev yehudaAttested (forAnimal forHuman : Bool) : Bool := forAnimal && !forHuman
abbrev distinctOpinions (yehudaForHuman : Bool) : Nat := if yehudaForHuman then 3 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["אימר", "דשמעת", "ליה", "לרבי", "יהודה", "לבהמה"]) ∧
    (yehudaAttested true false = true ∧ yehudaAttested a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 6 = ["דאם", "כן", "הוו", "להו", "תלתא", "תנאי"]) ∧
    (distinctOpinions true = 3 ∧ distinctOpinions false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FodderOnlyOrAlsoForPeople
