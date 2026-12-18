import VerifiedTalmud.Catalog
/-! 137a:6–7. Their hair makes sacks, not garments. The flag says whether the animal yields shearing. There is no shearing. -/
namespace Talmud.GiveHimNotHisSack
open Catalog

def paragraph6 : List String := ["אמר", "קרא", "(דברים", "יח,", "ד)", "תתן", "לו", "ולא", "לשקו"]
def paragraph7 : List String := ["אלא", "מעתה", "נוצה", "של", "עזים", "ליחייב", "בעינן", "גיזה", "וליכא"]

def words : List String := paragraph6 ++ paragraph7
abbrev firstWool2311 (shearable : Bool) := shearable

theorem textualCase  :
    ((words.drop 5).take 4 = ["תתן", "לו", "ולא", "לשקו"]) ∧
    (firstWool2311 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 3 = ["בעינן", "גיזה", "וליכא"]) ∧
    (firstWool2311 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiveHimNotHisSack
