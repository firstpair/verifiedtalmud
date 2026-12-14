import VerifiedTalmud.Catalog
/-! 35a:3–4. If the cupboard is a vessel it may be broken open, since building and demolition do not apply to vessels; if it is a tent it may not. Rabba and Rav Yosef link the two disputes: the one who purifies treats the large cupboard as a tent. -/
namespace Talmud.CupboardVesselOrTent
open Catalog

def paragraph3 : List String := ["רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "הכא", "במגדל", "של", "עץ", "עסקינן", "דמר", "סבר", "כלי", "הוא", "ואין", "בנין", "בכלים", "ואין", "סתירה", "בכלים", "ומר", "סבר", "אהל", "הוא"]
def paragraph4 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתנן", "הקיש", "על", "גבי", "שידה", "תיבה", "ומגדל", "טמאין", "רבי", "נחמיה", "ורבי", "שמעון", "מטהרין"]

def words : List String := paragraph3 ++ paragraph4
abbrev eruvValid (keyLost isVessel : Bool) := !keyLost || isVessel
def purifier (first : Bool) : Person := if first then «rabbi-nehemiyah» else «shimon-bar-yochai»
abbrev impure (knocked countsAsVessel : Bool) := knocked && countsAsVessel

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["רבה", "ורב"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["ורב", "יוסף"]) else
  if p = «rabbi-nehemiyah» then decide ((words.drop 35).take 2 = ["רבי", "נחמיה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 37).take 3 = ["ורבי", "שמעון", "מטהרין"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 8 = ["כלי", "הוא", "ואין", "בנין", "בכלים", "ואין", "סתירה", "בכלים"]) ∧
    (eruvValid true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-nehemiyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 7 = ["הקיש", "על", "גבי", "שידה", "תיבה", "ומגדל", "טמאין"]) ∧
    (purifier true = «rabbi-nehemiyah» ∧ purifier false = «shimon-bar-yochai» ∧ impure true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CupboardVesselOrTent
