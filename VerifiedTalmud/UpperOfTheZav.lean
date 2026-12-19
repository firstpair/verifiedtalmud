import VerifiedTalmud.Catalog
/-! 33a:1–2. His upper one. Also impure. -/
namespace Talmud.UpperOfTheZav
open Catalog

def paragraph1 : List String := ["אילימא", "תחתיו", "דזב", "(ויקרא", "ט״ו:י׳", ")", "מואיש", "אשר", "יגע", "במשכבו", "נפקא", "אלא", "הנוגע", "בכל", "אשר", "יהיה", "הזב", "תחתיו", "ומאי", "ניהו", "עליון", "של", "זב"]
def paragraph2 : List String := ["והנושא", "נמי", "יטמא", "ומאי", "ניהו", "נישא", "מ\"ט", "והנשא", "כתיב"]

def words : List String := paragraph1 ++ paragraph2
abbrev impure4277 : Bool := true

theorem textualCase  :
    ((words.drop 18).take 5 = ["ומאי", "ניהו", "עליון", "של", "זב"]) ∧
    (impure4277 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["והנושא", "נמי", "יטמא"]) ∧
    (impure4277 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperOfTheZav
