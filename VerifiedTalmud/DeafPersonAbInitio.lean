import VerifiedTalmud.Catalog
/-! 15a:23. The flags mark a deaf person, action ab initio, and Rabbi Meir’s view. On Rabbi Meir’s view the deaf person acts even ab initio. Following his teacher, a deaf person fulfils the obligation only after the fact, not ab initio. -/
namespace Talmud.DeafPersonAbInitio
open Catalog

def words : List String := ["השתא", "דאתית", "להכי", "אפילו", "תימא", "רבי", "יהודה", "כרביה", "סבירא", "ליה", "ולא", "קשיא", "הא", "רבי", "מאיר", "הא", "רבי", "יהודה."]

abbrev valid (deaf abInitio meirView : Bool) : Bool := !deaf || meirView || !abInitio

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 3 = ["הא", "רבי", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["תימא", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 3 = ["הא", "רבי", "מאיר"]) ∧
    (valid true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 3 = ["כרביה", "סבירא", "ליה"]) ∧
    (valid true true false = false ∧ valid true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeafPersonAbInitio
