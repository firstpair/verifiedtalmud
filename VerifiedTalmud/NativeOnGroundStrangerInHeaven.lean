import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42a:6–7. “Men and not oxen” is read as excluding only oxen that resemble men, the forewarned ones. The second flag marks the verse “the owner of the ox shall be clear”, which then exempts the innocuous ox as well. The flags mark an innocuous ox being liable and a forewarned ox being exempt. Rava’s saying about the native and the stranger rejects a reading in which both hold together. -/
namespace Talmud.NativeOnGroundStrangerInHeaven
open Catalog

def paragraph6 : List String := ["אמר", "רב", "עולא", "בריה", "דרב", "אידי", "איצטריך", "ס\"ד", "אמינא", "אנשים", "ולא", "שוורים", "הדומין", "לאנשים", "מה", "אנשים", "מועדין", "אף", "שוורים", "מועדין", "הא", "תם", "מיחייב", "כתב", "רחמנא", "בעל", "השור", "נקי", "דפטור"]
def paragraph7 : List String := ["אמר", "רבא", "יציבא", "בארעא", "וגיורא", "בשמי", "שמיא"]

def words : List String := paragraph6 ++ paragraph7
abbrev exemptFromOffspring (forewarned verseClears : Bool) := forewarned || verseClears
abbrev inverted (innocuousLiable forewarnedExempt : Bool) := innocuousLiable && forewarnedExempt

def inPassage (p : Person) : Bool :=
  if p = «rav-ulla-b-rav-idi» then decide ((words.drop 2).take 4 = ["עולא", "בריה", "דרב", "אידי"]) else
  if p = «rava» then decide ((words.drop 29).take 3 = ["אמר", "רבא", "יציבא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-ulla-b-rav-idi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 20).take 9 = ["הא", "תם", "מיחייב", "כתב", "רחמנא", "בעל", "השור", "נקי", "דפטור"]) ∧
    (exemptFromOffspring false v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (t m : Bool) :
    (inPassage «rav-ulla-b-rav-idi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 5 = ["יציבא", "בארעא", "וגיורא", "בשמי", "שמיא"]) ∧
    (inverted t m = true ↔ t = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases m <;> decide

end Talmud.NativeOnGroundStrangerInHeaven
