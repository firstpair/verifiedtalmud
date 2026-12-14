import VerifiedTalmud.Catalog
/-! 16a:5. List the named visitors in the order in which this paragraph seats or introduces them. The host is not entered. The following paragraph continues with a third visitor. -/
namespace Talmud.GoldenCouchSeating
open Catalog

def words : List String := ["תפסו", "לרבי", "יהושע", "והושיבהו", "על", "מטה", "של", "זהב", "א\"ל", "רבי", "אמור", "לתלמידך", "אחר", "וישב", "אמר", "לו", "מי", "הוא", "רבי", "אלעזר", "בן", "עזריה", "אמר", "ויש", "לו", "בן", "לעזריה", "חבירנו"]

abbrev seatedOrder : List Person := [«rabbi-yehoshua-b-hananyah», «rabbi-elazar-b-azaryah»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 2).take 1 = ["יהושע"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 19).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 0).take 8 = ["תפסו", "לרבי", "יהושע", "והושיבהו", "על", "מטה", "של", "זהב"]) ∧
    (seatedOrder.head? = some «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 10).take 4 = ["אמור", "לתלמידך", "אחר", "וישב"] ∧
     (words.drop 16).take 6 = ["מי", "הוא", "רבי", "אלעזר", "בן", "עזריה"]) ∧
    (seatedOrder.length = 2 ∧ seatedOrder.getLast? = some «rabbi-elazar-b-azaryah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoldenCouchSeating
