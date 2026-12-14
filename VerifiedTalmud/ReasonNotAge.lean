import VerifiedTalmud.Catalog
/-! 142b:10. The first flag chooses the criterion. Rabbi Avin, to whom Rabbi Abbahu sends him for the reasoning, is linked to the catalog’s Rabbi Avin. The matter depends on the reasoning and not on age. -/
namespace Talmud.ReasonNotAge
open Catalog

def words : List String := ["אמר", "ליה", "רבי", "אבהו", "לרבי", "ירמיה", "הלכתא", "כוותן", "או", "הלכתא", "כותייכו", "אמר", "ליה", "פשיטא", "דהלכתא", "כוותן", "דקשישנא", "מינייכו", "ולאו", "הלכתא", "כוותייכו", "דדרדקי", "אתון", "אמר", "ליה", "מידי", "בקשישותא", "תליא", "מילתא", "בטעמא", "תליא", "מילתא", "וטעמא", "מאי", "זיל", "לגביה", "דרבי", "אבין", "דאסברתה", "ניהליה"]

abbrev prevails (byAge older betterReason : Bool) : Bool := if byAge then older else betterReason

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 4 = ["רבי", "אבהו", "לרבי", "ירמיה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 4).take 3 = ["לרבי", "ירמיה", "הלכתא"]) else
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 36).take 3 = ["דרבי", "אבין", "דאסברתה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 14).take 4 = ["דהלכתא", "כוותן", "דקשישנא", "מינייכו"]) ∧
    (prevails true true false = true ∧ prevails true false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o r : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 25).take 7 = ["מידי", "בקשישותא", "תליא", "מילתא", "בטעמא", "תליא", "מילתא"]) ∧
    (prevails false o r = r) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.ReasonNotAge
