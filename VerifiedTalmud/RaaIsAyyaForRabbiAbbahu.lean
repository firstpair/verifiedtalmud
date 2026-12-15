import VerifiedTalmud.Catalog
/-! 63b:5–6. Birds: 0 da’a, 1 ra’a, 2 ayya, 3 dayya. Rabbi Abbahu identifies the ra’a with the ayya, named for its keen sight. Since Deuteronomy adds no new species, the Gemara concludes that da’a, ra’a and ayya are one; at this stage the dayya is not yet included. -/
namespace Talmud.RaaIsAyyaForRabbiAbbahu
open Catalog

def paragraph5 : List String := ["ופליגא", "דרבי", "אבהו", "דא\"ר", "אבהו", "ראה", "זו", "איה", "ולמה", "נקרא", "שמה", "ראה", "שרואה", "ביותר", "וכן", "הוא", "אומר", "(איוב", "כח,", "ז)", "נתיב", "לא", "ידעו", "עיט", "ולא", "שזפתו", "עין", "איה", "תנא", "עומדת", "בבבל", "ורואה", "נבלה", "בארץ", "ישראל"]
def paragraph6 : List String := ["מדראה", "היינו", "איה", "מכלל", "דדאה", "לאו", "היינו", "ראה", "מכדי", "משנה", "תורה", "לאוסופי", "הוא", "דאתא", "מאי", "שנא", "הכא", "דכתיב", "דאה", "ומאי", "שנא", "התם", "דלא", "כתיב", "דאה", "אלא", "לאו", "ש\"מ", "דאה", "וראה", "ואיה", "אחת", "היא"]

def words : List String := paragraph5 ++ paragraph6
abbrev holds (p : Person) (n : Nat) : Bool := decide (p = «rabbi-abahu») && decide (n = 1)
abbrev sameAsAyya (n : Nat) : Bool := decide (n ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 1).take 2 = ["דרבי", "אבהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 5).take 9 = ["ראה", "זו", "איה", "ולמה", "נקרא", "שמה", "ראה", "שרואה", "ביותר"]) ∧
    (holds «rabbi-abahu» 1 = true ∧ holds «rabbi-abahu» 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 63).take 5 = ["דאה", "וראה", "ואיה", "אחת", "היא"]) ∧
    (sameAsAyya 0 = true ∧ sameAsAyya 1 = true ∧ sameAsAyya 2 = true ∧ sameAsAyya 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RaaIsAyyaForRabbiAbbahu
