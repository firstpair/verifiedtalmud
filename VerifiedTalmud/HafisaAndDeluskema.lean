import VerifiedTalmud.Catalog
/-! 20b:4. Terms coded 1 ḥafisa, 2 deluskema; Rabba bar bar Ḥana says a ḥafisa is a small flask. Rabba bar Shmuel says a deluskema is an old man’s container; each term has its own definer. -/
namespace Talmud.HafisaAndDeluskema
open Catalog

def words : List String := ["מצא", "בחפיסה", "או", "בדלוסקמא:", "מאי", "חפיסה", "אמר", "רבה", "בר", "בר", "חנה", "חמת", "קטנה", "מאי", "דלוסקמא", "אמר", "רבה", "בר", "שמואל", "טליקא", "דסבי:"]

abbrev definer (term : Nat) : Person := if term = 1 then «rabbah-bar-bar-chanah» else «rabbah-bar-shmuel»

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 7).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbah-bar-shmuel» then decide ((words.drop 16).take 3 = ["רבה", "בר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 4).take 9 = ["מאי", "חפיסה", "אמר", "רבה", "בר", "בר", "חנה", "חמת", "קטנה"]) ∧
    (definer 1 = «rabbah-bar-bar-chanah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbah-bar-shmuel» = true ∧
     (words.drop 13).take 6 = ["מאי", "דלוסקמא", "אמר", "רבה", "בר", "שמואל"]) ∧
    (definer 2 = «rabbah-bar-shmuel» ∧ definer 1 ≠ definer 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HafisaAndDeluskema
