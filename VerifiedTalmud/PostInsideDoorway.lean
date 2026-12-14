import VerifiedTalmud.Catalog
/-! 9a:10. The first flag marks the space within the doorway. The second records an additional side post. Abaye cites the ruling as support for his own position. Only the cited rule is modeled. -/
namespace Talmud.PostInsideDoorway
open Catalog

def words : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דאמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "תוך", "הפתח", "צריך", "לחי", "אחר", "להתירו"]

abbrev permitted (inside extraPost : Bool) := !inside || extraPost

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 7).take 3 = ["חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["אמר", "רב", "תוך"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 6 = ["תוך", "הפתח", "צריך", "לחי", "אחר", "להתירו"]) ∧
    (permitted true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i p : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 3 = ["מנא", "אמינא", "לה"]) ∧
    (permitted i p = false ↔ i = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases p <;> decide

end Talmud.PostInsideDoorway
