import VerifiedTalmud.Catalog
/-! 59b:14. The flag says whether another shares the good news. His wife shares it. -/
namespace Talmud.BirthOfASon
open Catalog

def words : List String := ["וכל", "היכא", "דלית", "לאחרינא", "בהדיה", "לא", "מברך", "הטוב", "והמטיב", "והתניא", "אמרו", "ליה", "ילדה", "אשתו", "זכר", "אומר", "ברוך", "הטוב", "והמטיב", "התם", "נמי", "דאיכא", "אשתו", "בהדיה", "דניחא", "לה", "בזכר"]

abbrev goodAndDoesGood2741 (others : Bool) : Bool := others

theorem textualCase  :
    ((words.drop 0).take 9 = ["וכל", "היכא", "דלית", "לאחרינא", "בהדיה", "לא", "מברך", "הטוב", "והמטיב"]) ∧
    (goodAndDoesGood2741 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 8 = ["התם", "נמי", "דאיכא", "אשתו", "בהדיה", "דניחא", "לה", "בזכר"]) ∧
    (goodAndDoesGood2741 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BirthOfASon
