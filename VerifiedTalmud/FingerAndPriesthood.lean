import VerifiedTalmud.Catalog
/-! 24b:5. Both needed. Invalid. -/
namespace Talmud.FingerAndPriesthood
open Catalog

def words : List String := ["קא", "סלקא", "דעתין", "תרתי", "בעינן", "כדכתיב", "(ויקרא", "ד,", "כה)", "ולקח", "הכהן", "מדם", "החטאת", "באצבעו", "ויליף", "ממצורע", "דכתי'", "(ויקרא", "יד,", "טז)", "וטבל", "הכהן", "את", "אצבעו", "הימנית", "והרי", "קמיצה", "דלא", "כתיב", "בה", "אלא", "כהונה", "ותנן", "קמץ", "בשמאל", "פסול"]

abbrev invalid4914 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["קא", "סלקא", "דעתין", "תרתי", "בעינן"]) ∧
    (invalid4914 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["ותנן", "קמץ", "בשמאל", "פסול"]) ∧
    (invalid4914 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FingerAndPriesthood
