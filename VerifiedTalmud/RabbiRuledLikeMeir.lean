import VerifiedTalmud.Catalog
/-! 86b:6. Record the ruling as Rabbi Elazar’s message reports it. Only one ruling is reported. The passage notes that Rabbi also ruled like the Rabbis on another occasion. -/
namespace Talmud.RabbiRuledLikeMeir
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "תא", "שמע", "דשלח", "רבי", "אלעזר", "לגולה", "הורה", "רבי", "כר'", "מאיר", "והא", "כרבנן", "נמי", "אורי", "אלא", "לאו", "ש\"מ", "הא", "דאחריתא", "ש\"מ:"]

abbrev followed (p : Person) : Option Person := if p = «rabi» then some «rabbi-meir» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 1 = ["אלעזר"]) else
  if p = «rabi» then decide ((words.drop 9).take 2 = ["הורה", "רבי"]) else
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 2 = ["הורה", "רבי"]) ∧
    (followed «rabi» = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["דשלח", "רבי", "אלעזר", "לגולה"]) ∧
    (followed «rabbi-elazar-b-pedat» = none ∧ followed «rabbi-meir» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiRuledLikeMeir
