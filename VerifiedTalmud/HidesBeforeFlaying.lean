import VerifiedTalmud.Catalog
/-! 103b:16–17. The flag marks a disqualification that arose after flaying. Give the sprinkling and the flaying times on one scale. -/
namespace Talmud.HidesBeforeFlaying
open Catalog

def paragraph16 : List String := ["אימא", "סיפא", "כל", "הקדשים", "שאירע", "בהן", "פסול", "קודם", "הפשיטן", "אין", "עורותיהן", "לכהנים", "לאחר", "הפשיטן", "עורותיהן", "לכהנים", "אתאן", "לרבי", "דאמר", "הדם", "מרצה", "על", "העור", "בפני", "עצמו", "רישא", "רבי", "אלעזר", "ברבי", "שמעון", "סיפא", "רבי"]
def paragraph17 : List String := ["אמר", "אביי", "מדסיפא", "רבי", "היא", "רישא", "נמי", "רבי", "היא", "ומודה", "רבי", "שאין", "הפשט", "קודם", "זריקה"]

def words : List String := paragraph16 ++ paragraph17
abbrev toPriests (flayed : Bool) := flayed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 16).take 2 = ["אתאן", "לרבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 27).take 3 = ["אלעזר", "ברבי", "שמעון"]) else
  if p = «abaye» then decide ((words.drop 33).take 1 = ["אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 9 = ["קודם", "הפשיטן", "אין", "עורותיהן", "לכהנים", "לאחר", "הפשיטן", "עורותיהן", "לכהנים"]) ∧
    (toPriests f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s f : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 41).take 6 = ["ומודה", "רבי", "שאין", "הפשט", "קודם", "זריקה"]) ∧
    (s ≤ f → ¬ f < s) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HidesBeforeFlaying
