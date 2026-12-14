import VerifiedTalmud.Catalog
/-! 13b:7–8. The second flag records that the owner accepted the offering upon himself, which Rava treats like an obligation for Rabbi Shimon. One brought from surplus funds, marked by the third flag. -/
namespace Talmud.VoluntaryBurntOfferingSubstitute
open Catalog

def paragraph7 : List String := ["אמר", "ליה", "רב", "נחמן", "בר", "יצחק", "לרבא", "לרבי", "שמעון", "דאמר", "דבר", "הבא", "בחובה", "עולת", "חובה", "היא", "דעבדה", "תמורה", "הא", "עולת", "נדבה", "לא", "אמר", "ליה", "עולת", "נדבה", "נמי", "כיון", "דקבלה", "עליה", "עבדה", "תמורה"]
def paragraph8 : List String := ["ולא", "נצרכה", "אלא", "לעולה", "הבאה", "מן", "המותרות"]

def words : List String := paragraph7 ++ paragraph8
abbrev substitutes (obligatory accepted fromSurplus : Bool) := (obligatory || accepted) && !fromSurplus

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 2).take 5 = ["רב", "נחמן", "בר", "יצחק", "לרבא"]) else
  if p = «rava» then decide ((words.drop 6).take 3 = ["לרבא", "לרבי", "שמעון"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 3 = ["לרבי", "שמעון", "דאמר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 8 = ["עולת", "נדבה", "נמי", "כיון", "דקבלה", "עליה", "עבדה", "תמורה"]) ∧
    (substitutes false a false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (o a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 32).take 7 = ["ולא", "נצרכה", "אלא", "לעולה", "הבאה", "מן", "המותרות"]) ∧
    (substitutes o a true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

end Talmud.VoluntaryBurntOfferingSubstitute
