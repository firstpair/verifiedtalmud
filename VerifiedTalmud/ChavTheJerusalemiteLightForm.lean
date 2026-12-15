import VerifiedTalmud.Catalog
/-! 6b:11. The numbers are letters: חב has two, חייב four, so the mishna uses the shorter form. Rav Yehuda says in Rav’s name that this tanna is from Jerusalem and teaches in light language. -/
namespace Talmud.ChavTheJerusalemiteLightForm
open Catalog

def words : List String := ["כשהזיק", "חב", "המזיק", "חב", "המזיק", "חייב", "המזיק", "מיבעי", "ליה", "אמר", "רב", "יהודה", "אמר", "רב", "האי", "תנא", "ירושלמי", "הוא", "דתני", "לישנא", "קלילא"]

abbrev shorter (a b : Nat) : Bool := decide (a < b)
abbrev usesLightForm (jerusalemite : Bool) (len : Nat) : Bool := jerusalemite && decide (len ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 3 = ["כשהזיק", "חב", "המזיק"]) ∧
    (shorter 2 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 7 = ["האי", "תנא", "ירושלמי", "הוא", "דתני", "לישנא", "קלילא"]) ∧
    (usesLightForm true 2 = true ∧ usesLightForm false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChavTheJerusalemiteLightForm
