import VerifiedTalmud.Catalog
/-! 29a:7. The flag says whether it was Yom Kippur. Is there moonlight? -/
namespace Talmud.MoonlightOnYomKippur
open Catalog

def words : List String := ["שחטו", "את", "התמיד", "אימת", "אילימא", "בשאר", "ימות", "השנה", "לא", "סגיא", "דלאו", "כהן", "גדול", "אלא", "ביום", "הכפורים", "מאור", "הלבנה", "מי", "איכא"]

abbrev mistaken3124 (yomKippur : Bool) : Bool := !yomKippur

theorem textualCase  :
    ((words.drop 4).take 9 = ["אילימא", "בשאר", "ימות", "השנה", "לא", "סגיא", "דלאו", "כהן", "גדול"]) ∧
    (mistaken3124 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 7 = ["אלא", "ביום", "הכפורים", "מאור", "הלבנה", "מי", "איכא"]) ∧
    (mistaken3124 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MoonlightOnYomKippur
