import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4a:7–10. Count the Levite’s age in months. Rav Safra argues to Abaye that only Levites a month old were counted and so abrogated their status; one younger was not counted and should not have. The first flag marks a Levite mother, the second a Levite father. Mar, son of Rav Yosef, in Rava’s name: the Torah made firstborn status depend on opening the womb, so a Levite mother exempts her son even when the father is an Israelite. The ruling itself is Rav Adda bar Ahava’s, left unnamed because the catalog has two people of that name. -/
namespace Talmud.LeviteMotherAndTheMonthOld
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רב", "ספרא", "לאביי", "לדידך", "דאמרת", "בהמתם", "בן", "לוי", "דהוה", "ליה", "שה", "דאפקע", "ליפקע", "דלא", "הוה", "ליה", "שה", "דליפקע", "לא", "ליפקע"]
def paragraph8 : List String := ["בין", "לדידך", "בין", "לרבא", "בן", "חדש", "דאפקע", "ליפקע", "פחות", "מבן", "חדש", "דלא", "אפקע", "לא", "ליפקע"]
def paragraph9 : List String := ["לויה", "לא", "תיפקע", "אלמה", "אמר", "רב", "אדא", "בר", "אהבה", "לויה", "שילדה", "בנה", "פטור", "מחמש", "סלעים"]
def paragraph10 : List String := ["הא", "לא", "קשיא", "כדמר", "בריה", "דרב", "יוסף", "משמיה", "דרבא", "דאמר", "פטר", "רחם", "בפטר", "רחם", "תלה", "רחמנא"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev abrogates (ageMonths : Nat) : Bool := decide (ageMonths ≥ 1)
abbrev exemptFromRedemption (motherLevite fatherLevite : Bool) := motherLevite || fatherLevite

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 2).take 3 = ["רב", "ספרא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  if p = «rava» then decide ((words.drop 24).take 2 = ["בין", "לרבא"]) else
  if p = «mar-b-rav-yosef» then decide ((words.drop 55).take 4 = ["כדמר", "בריה", "דרב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-b-rav-yosef» = true ∧
     (words.drop 26).take 11 = ["בן", "חדש", "דאפקע", "ליפקע", "פחות", "מבן", "חדש", "דלא", "אפקע", "לא", "ליפקע"]) ∧
    (abrogates 1 = true ∧ abrogates 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «mar-b-rav-yosef» = true ∧
     (words.drop 62).take 6 = ["פטר", "רחם", "בפטר", "רחם", "תלה", "רחמנא"]) ∧
    (exemptFromRedemption true f = true ∧ exemptFromRedemption false false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.LeviteMotherAndTheMonthOld
