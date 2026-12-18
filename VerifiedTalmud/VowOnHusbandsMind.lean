import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 29b:17–18. The wording is singular. The flag marks the one who annuls. The flag marks a court award of maintenance from him. -/
namespace Talmud.VowOnHusbandsMind
open Catalog

def paragraph17 : List String := ["ואיבעית", "אימא", "אמר", "לך", "רבי", "אלעזר", "ולרב", "נחמן", "בר", "יצחק", "מי", "ניחא", "מי", "קתני", "יפרו", "יפר", "קתני", "אלא", "הכא", "במאי", "עסקינן", "שעמדה", "בדין", "ופסקו", "לה", "מזונות", "משלו"]
def paragraph18 : List String := ["וכדרב", "פנחס", "משמיה", "דרבא", "דאמר", "רב", "פנחס", "משמיה", "דרבא", "כל", "הנודרת", "על", "דעת", "בעלה", "היא", "נודרת:"]

def words : List String := paragraph17 ++ paragraph18
abbrev annulsAlone (supports : Bool) := supports

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 7).take 3 = ["נחמן", "בר", "יצחק"]) else
  if p = «rava» then decide ((words.drop 29).take 2 = ["משמיה", "דרבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph17.drop 4).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-pinehas» then decide ((paragraph18.drop 5).take 2 = ["רב", "פנחס"]) else
  false

theorem textualCase (a : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-pinehas» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["מי", "קתני", "יפרו", "יפר", "קתני"]) ∧
    ((a && true) = a)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-pinehas» = true) ∧
    ((inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["שעמדה", "בדין", "ופסקו", "לה", "מזונות", "משלו"]) ∧
    (annulsAlone s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowOnHusbandsMind
