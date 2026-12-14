import VerifiedTalmud.Catalog
/-! 18b:10–11. The flags mark Rava’s view and a meal offering of priests. For Rav Naḥman pouring by a non-priest is valid in an Israelite’s offering, from which a handful is taken, but not in a priest’s. The priests’ offering learns its pouring from the Israelite’s, so it too is valid when a non-priest pours. -/
namespace Talmud.PouringOilByANonPriest
open Catalog

def paragraph10 : List String := ["אמר", "רב", "נחמן", "לא", "קשיא", "כאן", "במנחת", "כהנים", "כאן", "במנחת", "ישראל", "מנחת", "ישראל", "דבת", "קמיצה", "היא", "מקמיצה", "ואילך", "מצות", "כהונה", "לימד", "על", "יציקה", "ובלילה", "שכשירה", "בזר", "מנחת", "כהנים", "דלאו", "בת", "קמיצה", "היא", "מעיקרא", "בעיא", "כהונה"]
def paragraph11 : List String := ["אמר", "ליה", "רבא", "מכדי", "מנחת", "כהנים", "מהיכא", "איתרבי", "ליציקה", "ממנחת", "ישראל", "מה", "התם", "כשירה", "בזר", "אף", "הכא", "נמי", "כשירה", "בזר"]

def words : List String := paragraph10 ++ paragraph11
abbrev fitByNonPriest (ravaView priestsOffering : Bool) := ravaView || !priestsOffering

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 37).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["כאן", "במנחת", "כהנים", "כאן", "במנחת", "ישראל"]) ∧
    (fitByNonPriest false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 9 = ["מה", "התם", "כשירה", "בזר", "אף", "הכא", "נמי", "כשירה", "בזר"]) ∧
    (fitByNonPriest true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PouringOilByANonPriest
