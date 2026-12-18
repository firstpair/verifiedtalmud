import VerifiedTalmud.Catalog
/-! 140a:14. The flags say whether the bird and eggs are kosher. The bird is kosher, so why exempt? -/
namespace Talmud.KosherBirdOnUncleanEggs
open Catalog

def words : List String := ["עוף", "טמא", "רובץ", "על", "ביצי", "עוף", "טהור:", "בשלמא", "עוף", "טמא", "רובץ", "על", "ביצי", "טהור", "בעינן", "צפור", "וליכא", "אלא", "עוף", "טהור", "רובץ", "על", "ביצי", "עוף", "טמא", "הא", "צפור", "הוא"]

abbrev exempt2855 (birdKosher eggsKosher : Bool) : Bool := !(birdKosher && eggsKosher)

theorem textualCase  :
    ((words.drop 0).take 7 = ["עוף", "טמא", "רובץ", "על", "ביצי", "עוף", "טהור:"]) ∧
    (exempt2855 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 11 = ["אלא", "עוף", "טהור", "רובץ", "על", "ביצי", "עוף", "טמא", "הא", "צפור", "הוא"]) ∧
    (exempt2855 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KosherBirdOnUncleanEggs
