import VerifiedTalmud.Catalog
/-! 118a:10. The flags mark in which of the two cases the dispute is stated. With only one case stated, one might think he concedes to Rabbi Tarfon in the other. -/
namespace Talmud.AkivaTarfonNecessity
open Catalog

def words : List String := ["ואי", "איתמר", "בהא", "בהא", "קאמר", "רבי", "עקיבא", "אבל", "בהך", "אימא", "מודה", "ליה", "לרבי", "טרפון", "צריכא"]

abbrev known (statedHere statedThere : Bool) := statedHere && statedThere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["עקיבא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 13).take 1 = ["טרפון"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 3).take 4 = ["בהא", "קאמר", "רבי", "עקיבא"]) ∧
    (known true false = false ∧ (known a b = true ↔ a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     (words.drop 7).take 8 = ["אבל", "בהך", "אימא", "מודה", "ליה", "לרבי", "טרפון", "צריכא"]) ∧
    (known true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AkivaTarfonNecessity
