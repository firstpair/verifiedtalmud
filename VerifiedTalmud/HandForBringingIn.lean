import VerifiedTalmud.Catalog
/-! 118b:1–2. Not for bringing in. Written for bringing in. -/
namespace Talmud.HandForBringingIn
open Catalog

def paragraph1 : List String := ["ואימא", "אם", "אינו", "ענין", "לשומר", "דנבלה", "תנהו", "ענין", "לשומר", "דעלמא", "שומר", "להכניס", "ושומר", "לצרף", "אבל", "יד", "להכניס", "לא"]
def paragraph2 : List String := ["אלא", "מעיקרא", "כי", "כתיבא", "יד", "אהכנסה", "כתיבא"]

def words : List String := paragraph1 ++ paragraph2
abbrev bringingIn4290 : Bool := true

theorem textualCase  :
    ((words.drop 14).take 4 = ["אבל", "יד", "להכניס", "לא"]) ∧
    (bringingIn4290 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 7 = ["אלא", "מעיקרא", "כי", "כתיבא", "יד", "אהכנסה", "כתיבא"]) ∧
    (bringingIn4290 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandForBringingIn
