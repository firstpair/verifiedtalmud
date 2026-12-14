import VerifiedTalmud.Catalog
/-! 25a:19–20. Burnt and peace offerings come both as obligations and as gifts; he suggests the same for the provisional guilt offering. Burnt and peace offerings are written chiefly as gifts; the provisional guilt offering is written chiefly as an obligation. -/
namespace Talmud.UncertainGuiltAsGift
open Catalog

def paragraph19 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "דילמא", "אשם", "תלוי", "כעולה", "ושלמים", "מה", "עולה", "ושלמים", "דאתו", "בחובה", "ואתו", "בנדבה", "אשם", "תלוי", "נמי", "דאתי", "בחובה", "אתי", "נמי", "בנדבה"]
def paragraph20 : List String := ["א\"ל", "עולה", "ושלמים", "עיקר", "בנדבה", "כתיבי", "אשם", "תלוי", "עיקר", "בחובה", "כתיב"]

def words : List String := paragraph19 ++ paragraph20
abbrev alsoAsGift (comesAsObligation likeBurntOffering : Bool) := comesAsObligation && likeBurntOffering
abbrev mayVolunteer (writtenAsGift writtenAsObligation : Bool) := writtenAsGift && !writtenAsObligation

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 19).take 8 = ["אשם", "תלוי", "נמי", "דאתי", "בחובה", "אתי", "נמי", "בנדבה"]) ∧
    (alsoAsGift true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 33).take 5 = ["אשם", "תלוי", "עיקר", "בחובה", "כתיב"]) ∧
    (mayVolunteer true false = true ∧ mayVolunteer false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncertainGuiltAsGift
