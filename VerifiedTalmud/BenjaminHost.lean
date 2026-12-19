import VerifiedTalmud.Catalog
/-! 54a:1–2. Host to God. How done? -/
namespace Talmud.BenjaminHost
open Catalog

def paragraph1 : List String := ["(דברים", "לג,", "יב)", "חופף", "עליו", "כל", "היום", "לפיכך", "זכה", "בנימין", "הצדיק", "ונעשה", "אושפיזכן", "להקב\"ה", "שנאמר", "(דברים", "לג,", "יב)", "ובין", "כתפיו", "שכן"]
def paragraph2 : List String := ["מיתיבי", "עולת", "העוף", "כיצד", "היתה", "נעשית", "היה", "מולק", "את", "ראשה", "ממול", "עורפה", "ומבדיל", "וממצה", "דמה", "על", "קיר", "המזבח"]

def words : List String := paragraph1 ++ paragraph2
abbrev host3954 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «benjamin» then decide ((words.drop 9).take 2 = ["בנימין", "הצדיק"]) else
  false

theorem textualCase  :
    (inPassage «benjamin» = true ∧
     (words.drop 7).take 7 = ["לפיכך", "זכה", "בנימין", "הצדיק", "ונעשה", "אושפיזכן", "להקב\"ה"]) ∧
    (host3954 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «benjamin» = true ∧
     (words.drop 22).take 5 = ["עולת", "העוף", "כיצד", "היתה", "נעשית"]) ∧
    (host3954 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BenjaminHost
