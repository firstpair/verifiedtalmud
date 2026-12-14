import VerifiedTalmud.Catalog
/-! 29b:17–18. The wording is singular. The flag marks the one who annuls. The flag marks a court award of maintenance from him. Rav Pinḥas, who reports Rava’s principle, is not identified with a catalog entry. -/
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

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["מי", "קתני", "יפרו", "יפר", "קתני"]) ∧
    ((a && true) = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     (words.drop 21).take 6 = ["שעמדה", "בדין", "ופסקו", "לה", "מזונות", "משלו"]) ∧
    (annulsAlone s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VowOnHusbandsMind
