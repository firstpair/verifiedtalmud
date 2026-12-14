import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 47a:17–18. The first flag marks death by execution, the second death while still wicked. Abaye cites Rav Shemaya’s baraita that one who dies in wickedness has no atonement. Rava distinguishes execution, an unnatural death, which does bring atonement. -/
namespace Talmud.DiedOrExecutedInWickedness
open Catalog

def paragraph17 : List String := ["א\"ל", "אביי", "מי", "סברת", "מת", "מתוך", "רשעו", "הויא", "ליה", "כפרה", "מת", "מתוך", "רשעו", "לא", "הויא", "ליה", "כפרה", "דתני", "רב", "שמעיה", "יכול", "אפילו", "פירשו", "אבותיו", "מדרכי", "ציבור", "יטמא", "ת\"ל", "בעמיו", "בעושה", "מעשה", "עמיו"]
def paragraph18 : List String := ["א\"ל", "רבא", "מי", "קא", "מדמית", "נהרג", "מתוך", "רשעו", "למת", "מתוך", "רשעו", "מת", "מתוך", "רשעו", "כיון", "דכי", "אורחיה", "קמיית", "לא", "הויא", "ליה", "כפרה", "נהרג", "מתוך", "רשעו", "כיון", "דלאו", "כי", "אורחיה", "מיית", "הויא", "ליה", "כפרה"]

def words : List String := paragraph17 ++ paragraph18
abbrev atoned (executed diedInWickedness : Bool) := executed || !diedInWickedness

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["אביי", "מי", "סברת"]) else
  if p = «rav-shemaya» then decide ((words.drop 18).take 2 = ["רב", "שמעיה"]) else
  if p = «rava» then decide ((words.drop 33).take 4 = ["רבא", "מי", "קא", "מדמית"]) else
  false

theorem textualCase (e w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-shemaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["מת", "מתוך", "רשעו", "לא", "הויא", "ליה", "כפרה"]) ∧
    (atoned false true = false ∧ (atoned e w = false ↔ (e = false ∧ w = true))) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-shemaya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 54).take 11 = ["נהרג", "מתוך", "רשעו", "כיון", "דלאו", "כי", "אורחיה", "מיית", "הויא", "ליה", "כפרה"]) ∧
    (atoned true w = true ∧ atoned false w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DiedOrExecutedInWickedness
