import VerifiedTalmud.Catalog
/-! 57a:10. The flag records a dislocated thigh. Other defects are outside this record. Record the chain as Rabbi Abba heard it. Rabbi Abba is the listener and is given no source. -/
namespace Talmud.DislocatedThighChain
open Catalog

def words : List String := ["כי", "סליק", "ר'", "אבא", "אשכחיה", "לרבי", "זירא", "דיתיב", "וקאמר", "אמר", "רב", "הונא", "אמר", "רב", "שמוטת", "ירך", "בעוף", "טרפה", "אמר", "ליה", "חיי", "דמר", "מיומא", "דסליק", "מר", "להכא"]

abbrev tereifa (dislocated : Bool) := dislocated
abbrev source (p : Person) : Option Person := if p = «rav-huna» then some «rav» else if p = «rav-zera» then some «rav-huna» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 3).take 2 = ["אבא", "אשכחיה"]) else
  if p = «rav-zera» then decide ((words.drop 6).take 1 = ["זירא"]) else
  if p = «rav-huna» then decide ((words.drop 11).take 1 = ["הונא"]) else
  if p = «rav» then decide ((words.drop 12).take 3 = ["אמר", "רב", "שמוטת"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 4 = ["שמוטת", "ירך", "בעוף", "טרפה"]) ∧
    (tereifa d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 7 = ["דיתיב", "וקאמר", "אמר", "רב", "הונא", "אמר", "רב"]) ∧
    (source «rav-zera» = some «rav-huna» ∧ source «rav-huna» = some «rav» ∧ source «rav» = none ∧ source «rabbi-abba» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DislocatedThighChain
