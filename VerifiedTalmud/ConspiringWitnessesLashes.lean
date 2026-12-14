import VerifiedTalmud.Catalog
/-! 86b:3. This follows the proposed resolution of the unassigned dispute. The other view then falls to Rabbi Yoḥanan. -/
namespace Talmud.ConspiringWitnessesLashes
open Catalog

def words : List String := ["והא", "איתמר", "עידי", "גניבה", "בנפש", "שהוזמו", "חזקיה", "ורבי", "יוחנן", "חד", "אמר", "לוקין", "וחד", "אמר", "אין", "לוקין", "ואמרינן", "תסתיים", "דחזקיה", "דאמר", "לוקין", "מדאמר", "חזקיה", "אין", "נהרגין"]

abbrev flogged (p : Person) : Option Bool := if p = «hizkiyah-b-hiyya» then some true else if p = «rabbi-yochanan-b-napacha» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 6).take 1 = ["חזקיה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["תסתיים", "דחזקיה", "דאמר", "לוקין"]) ∧
    (flogged «hizkiyah-b-hiyya» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["חד", "אמר", "לוקין", "וחד", "אמר", "אין", "לוקין"]) ∧
    (flogged «hizkiyah-b-hiyya» ≠ flogged «rabbi-yochanan-b-napacha» ∧ flogged «rabbi-yochanan-b-napacha» = some false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConspiringWitnessesLashes
