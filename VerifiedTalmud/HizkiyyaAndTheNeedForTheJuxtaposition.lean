import VerifiedTalmud.Catalog
/-! 84b:10–11. The answer refers to the school of Ḥizkiyya. The option records whether this explanation is available to the interpreter. For a reader who does not accept that school’s teaching the proposed explanation is unavailable. The last words repeat the original question. -/
namespace Talmud.HizkiyyaAndTheNeedForTheJuxtaposition
open Catalog

def paragraph10 : List String := ["אלא", "הקישא", "למה", "לי", "לכדתניא", "דבי", "חזקיה"]
def paragraph11 : List String := ["הניחא", "למאן", "דאית", "ליה", "תנא", "דבי", "חזקיה", "אלא", "למאן", "דלית", "ליה", "תנא", "דבי", "חזקיה", "היקישא", "למה", "לי"]

def words : List String := paragraph10 ++ paragraph11
abbrev explanation (acceptsSchool : Bool) := if acceptsSchool then some «hizkiyah-b-hiyya» else none

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 1 = ["חזקיה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 7 = ["אלא", "הקישא", "למה", "לי", "לכדתניא", "דבי", "חזקיה"]) ∧
    (explanation true = some «hizkiyah-b-hiyya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 14).take 10 = ["אלא", "למאן", "דלית", "ליה", "תנא", "דבי", "חזקיה", "היקישא", "למה", "לי"]) ∧
    (explanation false = none ∧ (words.reverse.take 2).reverse = ["למה","לי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HizkiyyaAndTheNeedForTheJuxtaposition
