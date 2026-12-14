import VerifiedTalmud.Catalog
/-! 82a:7–8. Reasons: 1 not to shame one who has no wood (Rav Yosef), 2 suspicion that he took the altar’s wood (Rava). Reeds and palm branches unfit for the altar: no suspicion arises, so Rava permits them; the poor would still be shamed, so Rav Yosef forbids. -/
namespace Talmud.OwnWoodBeforeTheTemple
open Catalog

def paragraph7 : List String := ["רב", "יוסף", "אמר", "שלא", "לבייש", "את", "מי", "שאין", "לו", "רבא", "אמר", "מפני", "החשד"]
def paragraph8 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאייתי", "קני", "וחריותא", "דלא", "חזי", "למערכה"]

def words : List String := paragraph7 ++ paragraph8
abbrev reason (p : Person) : Nat := if p = «rav-yosef-b-chiyya» then 1 else if p = «rava» then 2 else 0
abbrev refused (p : Person) (unfitWood : Bool) : Bool := if p = «rav-yosef-b-chiyya» then true else if p = «rava» then !unfitWood else false

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 3 = ["רב", "יוסף", "אמר"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["רבא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 10 = ["שלא", "לבייש", "את", "מי", "שאין", "לו", "רבא", "אמר", "מפני", "החשד"]) ∧
    (reason «rav-yosef-b-chiyya» = 1 ∧ reason «rava» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 8 = ["איכא", "בינייהו", "דאייתי", "קני", "וחריותא", "דלא", "חזי", "למערכה"]) ∧
    (refused «rav-yosef-b-chiyya» true = true ∧ refused «rava» true = false ∧ refused «rava» false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OwnWoodBeforeTheTemple
