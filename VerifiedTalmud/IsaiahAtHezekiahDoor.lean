import VerifiedTalmud.Catalog
/-! 26a:11. Record the visitor and the person visited. The question asks why Isaiah was there. The answer has him come to the sick king. -/
namespace Talmud.IsaiahAtHezekiahDoor
open Catalog

def words : List String := ["וישעיהו", "מאי", "בעי", "התם", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "מלמד", "שחלה", "חזקיה", "והלך", "ישעיהו", "והושיב", "ישיבה", "על", "פתחו"]

abbrev visited (p : Person) : Option Person := if p = «isaiah» then some «hezekiah» else none

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 16).take 1 = ["ישעיהו"]) else
  if p = «hezekiah» then decide ((words.drop 14).take 1 = ["חזקיה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 5).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 11).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["שחלה", "חזקיה", "והלך", "ישעיהו", "והושיב", "ישיבה", "על", "פתחו"]) ∧
    (visited «isaiah» = some «hezekiah») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     inPassage «hezekiah» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["וישעיהו", "מאי", "בעי", "התם"]) ∧
    (visited «hezekiah» = none ∧ visited «isaiah» ≠ visited «hezekiah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsaiahAtHezekiahDoor
