import VerifiedTalmud.Catalog
/-! 124b:6–8. Assume both pieces are individually below the measure, and encode the reported cancellation on skin. Replacing skin with a splinter changes the result just when the second portion covers the first portion’s shortfall. For two equal halves on a support allowing combination, reducing either half by a positive amount leaves the pair short. The calculation presupposes a nonzero half. -/
namespace Talmud.DosaAndTheTwoHalfMeasures
open Catalog

def paragraph6 : List String := ["או", "אמר", "רבי", "דוסא", "בן", "הרכינס", "התם", "אין", "מאהיל", "וחוזר", "ומאהיל", "הכא", "נמי", "אין", "נוגע", "וחוזר", "ונוגע"]
def paragraph7 : List String := ["ומדרבי", "דוסא", "בן", "הרכינס", "כרבי", "ישמעאל", "רבנן", "כרבי", "עקיבא", "והא", "ר'", "עקיבא", "טהורי", "קא", "מטהר"]
def paragraph8 : List String := ["עד", "כאן", "לא", "קא", "מטהר", "רבי", "עקיבא", "אלא", "בעור", "אבל", "בעלמא", "מטמא", "כדקתני", "סיפא", "ומודה", "רבי", "עקיבא", "בב'", "חצאי", "זיתים", "שתחבן", "בקיסם", "והסיטן", "שהוא", "טמא", "ומפני", "מה", "ר\"ע", "מטהר", "בעור", "מפני", "שהעור", "מבטלן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
def combined (skin : Bool) (x y unit : Nat) := skin = false ∧ unit ≤ x+y

def inPassage (p : Person) : Bool :=
  if p = «rabbi-dosa-b-harkinas» then decide ((words.drop 2).take 4 = ["רבי", "דוסא", "בן", "הרכינס"]) else
  if p = «rabbi-akiva» then decide ((words.drop 37).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (x y u : Nat) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 46).take 11 = ["ומודה", "רבי", "עקיבא", "בב'", "חצאי", "זיתים", "שתחבן", "בקיסם", "והסיטן", "שהוא", "טמא"] ∧
     (words.drop 62).take 3 = ["מפני", "שהעור", "מבטלן"]) ∧
    (x < u → y < u → ((combined false x y u ∧ ¬ combined true x y u) ↔ u-x ≤ y)) := by
  refine ⟨by decide, ?_⟩
  simp [combined]; omega

theorem consequence (h d : Nat) :
    (inPassage «rabbi-dosa-b-harkinas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 13).take 4 = ["אין", "נוגע", "וחוזר", "ונוגע"] ∧
     (words.drop 32).take 9 = ["עד", "כאן", "לא", "קא", "מטהר", "רבי", "עקיבא", "אלא", "בעור"]) ∧
    (0 < h → (combined false (h-d) h (2*h) ↔ d = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [combined]; omega

end Talmud.DosaAndTheTwoHalfMeasures
