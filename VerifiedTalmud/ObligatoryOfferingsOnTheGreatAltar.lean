import VerifiedTalmud.Catalog
/-! 118a:1–2. The first flag marks the great public altar, the second a compulsory offering. Rabbi Yehuda is the Tanna. That a non-priest is fit to serve at a private altar. -/
namespace Talmud.ObligatoryOfferingsOnTheGreatAltar
open Catalog

def paragraph1 : List String := ["ורבי", "יהודה", "אמר", "לך", "כי", "כתיב", "הישר", "(בעיניו)", "הוא", "דכתיב", "אבל", "בבמה", "גדולה", "אפילו", "חובות", "נמי", "ליקרוב"]
def paragraph2 : List String := ["אלא", "הא", "כתיב", "איש", "לאו", "למימרא", "דאיש", "ישרות", "הוא", "דליקרוב", "הא", "חובות", "לא", "ליקרוב", "כי", "כתיב", "איש", "להכשיר", "את", "הזר"]

def words : List String := paragraph1 ++ paragraph2
abbrev allowedOnBama (great obligatory : Bool) := great || !obligatory
abbrev qualified (priest smallBama : Bool) := priest || smallBama

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["ורבי", "יהודה", "אמר", "לך"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 7 = ["אבל", "בבמה", "גדולה", "אפילו", "חובות", "נמי", "ליקרוב"]) ∧
    (allowedOnBama true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 6 = ["כי", "כתיב", "איש", "להכשיר", "את", "הזר"]) ∧
    (qualified false true = true ∧ qualified false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ObligatoryOfferingsOnTheGreatAltar
