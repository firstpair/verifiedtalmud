import VerifiedTalmud.Catalog
/-! 25a:1–2. The flag says whether the ḥalitza is invalid. None disqualify but the last. -/
namespace Talmud.MinorAndClothShoe
open Catalog

def paragraph1 : List String := ["קטן", "ואנפיליא", "פסולות", "ואין", "פוסלות"]
def paragraph2 : List String := ["זעירי", "אמר", "כולן", "אין", "פוסלין", "חוץ", "מן", "האחרון"]

def words : List String := paragraph1 ++ paragraph2
abbrev disqualifies3203 (invalid : Bool) : Bool := !invalid

theorem textualCase  :
    ((words.drop 0).take 5 = ["קטן", "ואנפיליא", "פסולות", "ואין", "פוסלות"]) ∧
    (disqualifies3203 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 8 = ["זעירי", "אמר", "כולן", "אין", "פוסלין", "חוץ", "מן", "האחרון"]) ∧
    (disqualifies3203 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorAndClothShoe
