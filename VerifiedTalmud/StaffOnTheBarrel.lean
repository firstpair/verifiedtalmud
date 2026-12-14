import VerifiedTalmud.Catalog
/-! 41a:14–15. The first flag marks that his things are still on the animal. This theorem assumes an act of acquisition. The Gemara objects to the answer in Rav’s name that he has not pulled the animal. -/
namespace Talmud.StaffOnTheBarrel
open Catalog

def paragraph14 : List String := ["והוינן", "בה", "משום", "דהניח", "מקלו", "ותרמילו", "עליה", "חייב", "הא", "שקלינהו"]
def paragraph15 : List String := ["אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "אמר", "רב", "בעודן", "עליה", "וכי", "עודן", "עליה", "מאי", "הוי", "הא", "לא", "משכה"]

def words : List String := paragraph14 ++ paragraph15
abbrev robberLiable (stillOnIt pulled : Bool) := stillOnIt && pulled

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 13).take 3 = ["רבה", "בר", "אבוה"]) else
  if p = «rav» then decide ((words.drop 16).take 3 = ["אמר", "רב", "בעודן"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 2).take 8 = ["משום", "דהניח", "מקלו", "ותרמילו", "עליה", "חייב", "הא", "שקלינהו"]) ∧
    (robberLiable u true = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 18).take 2 = ["בעודן", "עליה"] ∧
     (words.drop 20).take 8 = ["וכי", "עודן", "עליה", "מאי", "הוי", "הא", "לא", "משכה"]) ∧
    (robberLiable u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.StaffOnTheBarrel
