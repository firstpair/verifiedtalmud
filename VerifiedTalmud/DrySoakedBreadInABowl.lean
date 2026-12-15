import VerifiedTalmud.Catalog
/-! 39a:13–14. First flag: the bread is soaked dry bread; second: a whole loaf is also present. One recites “Who brings forth bread” over it even then. First flag: the loaf is cut before the blessing ends; second: it is a whole loaf. Since one cuts before the blessing, the blessing over a loaf also ends on a slice. Rabbi Ḥiyya is the Tanna rabbi-chiyya. -/
namespace Talmud.DrySoakedBreadInABowl
open Catalog

def paragraph13 : List String := ["אמר", "רב", "חייא", "בר", "אשי", "פת", "צנומה", "בקערה", "מברכין", "עליה", "המוציא", "ופליגא", "דר'", "חייא", "דאמר", "ר'", "חייא", "צריך", "שתכלה", "ברכה", "עם", "הפת"]
def paragraph14 : List String := ["מתקיף", "לה", "רבא", "מאי", "שנא", "צנומה", "דלא", "משום", "דכי", "כליא", "ברכה", "אפרוסה", "קא", "כליא", "על", "הפת", "נמי", "כי", "קא", "גמרה", "אפרוסה", "גמרה"]

def words : List String := paragraph13 ++ paragraph14
abbrev hamotzi (soakedBread : Bool) (wholeLoafPresent : Bool) : Bool := soakedBread || !wholeLoafPresent
abbrev endsOnSlice (cutBeforeBlessing : Bool) (wholeLoaf : Bool) : Bool := cutBeforeBlessing || !wholeLoaf

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 1).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 2).take 1 = ["חייא"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 6 = ["פת", "צנומה", "בקערה", "מברכין", "עליה", "המוציא"]) ∧
    (hamotzi true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rava» = true ∧
     (words.drop 36).take 8 = ["על", "הפת", "נמי", "כי", "קא", "גמרה", "אפרוסה", "גמרה"]) ∧
    (endsOnSlice true w = true ∧ endsOnSlice false true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.DrySoakedBreadInABowl
