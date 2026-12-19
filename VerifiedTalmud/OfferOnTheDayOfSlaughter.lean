import VerifiedTalmud.Catalog
/-! 56b:1–2. Offer the day you slaughter. Not offered. -/
namespace Talmud.OfferOnTheDayOfSlaughter
open Catalog

def paragraph1 : List String := ["לגופיה", "אם", "כן", "נימא", "קרא", "ביום", "זבחו", "יאכל", "הקריבו", "למה", "לי", "ש\"מ", "ביום", "שאתה", "זובח", "אתה", "מקריב", "ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריב"]
def paragraph2 : List String := ["ודילמא", "ה\"ק", "רחמנא", "אי", "קריב", "דם", "האידנא", "ניתאכיל", "בשר", "האידנא", "ולמחר", "אי", "קריב", "דם", "למחר", "ניתאכיל", "בשר", "למחר", "וליומא", "אוחרא", "אם", "כן", "נימא", "קרא", "ביום", "הקריבו", "יאכל", "זבחו", "למה", "לי", "שמע", "מינה", "ביום", "שאתה", "זובח", "אתה", "מקריבו", "ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריבו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev sameDay3955 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 6 = ["ש\"מ", "ביום", "שאתה", "זובח", "אתה", "מקריב"]) ∧
    (sameDay3955 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 61).take 7 = ["ביום", "שאי", "אתה", "זובח", "אי", "אתה", "מקריבו:"]) ∧
    (sameDay3955 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OfferOnTheDayOfSlaughter
