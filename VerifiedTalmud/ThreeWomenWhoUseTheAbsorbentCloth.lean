import VerifiedTalmud.Catalog
/-! 45a:11–12. The flags mark a minor, a pregnant woman and a nursing woman. Any one of these may engage in intercourse with an absorbent cloth; a minor may whatever the other flags. The flags are as before. A nursing woman is included lest she wean her child and it die; for a woman who is neither a minor nor pregnant, permission depends only on nursing. -/
namespace Talmud.ThreeWomenWhoUseTheAbsorbentCloth
open Catalog

def paragraph11 : List String := ["ומי", "מעברה", "והתני", "רב", "ביבי", "קמיה", "דרב", "נחמן", "ג'", "נשים", "משמשות", "במוך", "קטנה", "מעוברת", "ומניקה"]
def paragraph12 : List String := ["קטנה", "שמא", "תתעבר", "ותמות", "מעוברת", "שמא", "תעשה", "עוברה", "סנדל", "מניקה", "שמא", "תגמול", "את", "בנה", "וימות"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayUseCloth (minor pregnant nursing : Bool) : Bool := minor || pregnant || nursing

def inPassage (p : Person) : Bool :=
  if p = «rav-bivi» then decide ((words.drop 4).take 1 = ["ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 1 = ["נחמן"]) else
  false

theorem textualCase (p n : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 6 = ["נשים", "משמשות", "במוך", "קטנה", "מעוברת", "ומניקה"]) ∧
    (mayUseCloth true p n = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 24).take 6 = ["מניקה", "שמא", "תגמול", "את", "בנה", "וימות"]) ∧
    (mayUseCloth false false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ThreeWomenWhoUseTheAbsorbentCloth
