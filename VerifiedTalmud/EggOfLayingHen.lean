import VerifiedTalmud.Catalog
/-! 2b:6–8. Not eaten. Preparation. -/
namespace Talmud.EggOfLayingHen
open Catalog

def paragraph6 : List String := ["ולפלוגי", "בתרנגולת", "להודיעך", "כחן", "דבית", "הלל", "דבמוקצה", "אסרי", "וכי", "תימא", "כח", "דהתירא", "עדיף", "ונפלוג", "בתרוייהו"]
def paragraph7 : List String := ["תרנגולת", "העומדת", "לגדל", "ביצים", "היא", "וביצתה", "בית", "שמאי", "אומרים", "תאכל", "ובית", "הלל", "אומרים", "לא", "תאכל"]
def paragraph8 : List String := ["אלא", "אמר", "רבה", "לעולם", "בתרנגולת", "העומדת", "לאכילה", "וביום", "טוב", "שחל", "להיות", "אחר", "השבת", "עסקינן", "ומשום", "הכנה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev eaten5067 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 31).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 5 = ["ובית", "הלל", "אומרים", "לא", "תאכל"]) ∧
    (eaten5067 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 37).take 9 = ["וביום", "טוב", "שחל", "להיות", "אחר", "השבת", "עסקינן", "ומשום", "הכנה"]) ∧
    (eaten5067 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EggOfLayingHen
