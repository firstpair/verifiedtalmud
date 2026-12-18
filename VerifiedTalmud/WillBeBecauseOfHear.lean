import VerifiedTalmud.Catalog
/-! 33a:1–2. The flag says whether “will be” is needed for another reason. It is needed because of “hear”. -/
namespace Talmud.WillBeBecauseOfHear
open Catalog

def paragraph1 : List String := ["כל", "התורה", "בכל", "לשון", "נאמרה", "דאי", "סלקא", "דעתך", "בלשון", "הקודש", "נאמרה", "והיו", "דכתב", "רחמנא", "למה", "לי"]
def paragraph2 : List String := ["איצטריך", "משום", "דכתיב", "שמע"]

def words : List String := paragraph1 ++ paragraph2
abbrev anyLanguage3162 (needed : Bool) : Bool := !needed

theorem textualCase  :
    ((words.drop 0).take 5 = ["כל", "התורה", "בכל", "לשון", "נאמרה"]) ∧
    (anyLanguage3162 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 4 = ["איצטריך", "משום", "דכתיב", "שמע"]) ∧
    (anyLanguage3162 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WillBeBecauseOfHear
