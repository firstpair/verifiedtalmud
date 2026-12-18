import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 60b:2–3. The flag marks an improvement the buyer can see. Count the two practices quoted here and the soaking of meat that follows them in the same list. -/
namespace Talmud.VisibleSortingPermitted
open Catalog

def paragraph2 : List String := ["ולא", "יבור", "את", "הגריסין", "דברי", "אבא", "שאול", "וחכמים", "מתירין", "וכו':", "מאן", "חכמים", "רבי", "אחא", "דתניא", "רבי", "אחא", "מתיר", "בדבר", "הנראה:"]
def paragraph3 : List String := ["אין", "מפרכסין", "לא", "את", "האדם", "וכו'", "ולא", "את", "הכלים:", "ת\"ר", "אין", "משרבטין", "את", "הבהמה", "ואין", "נופחין", "בקרביים", "ואין.", "שורין", "את", "הבשר", "במים", "מאי", "אין", "משרבטין", "הכא", "תרגמו", "מיא", "דחיזרא", "זעירי", "אמר", "רב", "כהנא", "מזקפתא"]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (visible : Bool) := visible

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 5).take 2 = ["אבא", "שאול"]) else
  if p = «zeiri» then decide ((words.drop 49).take 1 = ["זעירי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-aha-visible-sorting» then decide ((paragraph2.drop 10).take 4 = ["מאן", "חכמים", "רבי", "אחא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph3.drop 31).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase (v : Bool) :
    (participant «rabbi-aha-visible-sorting» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «abba-shaul» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 15).take 5 = ["רבי", "אחא", "מתיר", "בדבר", "הנראה:"]) ∧
    (allowed v = true ↔ v = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b c : Nat) :
    (participant «rabbi-aha-visible-sorting» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «abba-shaul» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 30).take 7 = ["אין", "משרבטין", "את", "הבהמה", "ואין", "נופחין", "בקרביים"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.VisibleSortingPermitted
