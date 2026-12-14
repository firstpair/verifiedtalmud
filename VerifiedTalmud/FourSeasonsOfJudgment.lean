import VerifiedTalmud.Catalog
/-! 16a:9–10. Count the three judgments over grain, fruit and water and the one over humankind. Rav Ḥisda’s discussion treats both examination and visitation as scrutiny. -/
namespace Talmud.FourSeasonsOfJudgment
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "האי", "תנא", "דבי", "ר'", "ישמעאל", "היא", "דתנא", "דבי", "ר'", "ישמעאל", "בארבעה", "פרקים", "העולם", "נידון", "בפסח", "על", "התבואה", "בעצרת", "על", "פירות", "האילן", "בחג", "נידונין", "על", "המים", "ואדם", "נידון", "בר\"ה", "וגזר", "דין", "שלו", "נחתם", "ביוה\"כ", "וכי", "קתני", "מתני'", "אתחלת", "דין"]
def paragraph10 : List String := ["אמר", "רב", "חסדא", "מ\"ט", "דר'", "יוסי", "כדקאמר", "טעמיה", "ותפקדנו", "לבקרים", "אנן", "הכי", "קאמרינן", "מ\"ט", "לא", "אמר", "כר'", "נתן", "בחינה", "עיוני", "בעלמא", "היא", "פקידה", "נמי", "עיוני", "בעלמא", "היא"]

def words : List String := paragraph9 ++ paragraph10
abbrev decisive (scrutinyOnly : Bool) := !scrutinyOnly

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  if p = «rav-chisda» then decide ((words.drop 42).take 1 = ["חסדא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 45).take 1 = ["יוסי"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 57).take 1 = ["נתן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 12).take 4 = ["בארבעה", "פרקים", "העולם", "נידון"]) ∧
    (a = 3 → b = 1 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 58).take 9 = ["בחינה", "עיוני", "בעלמא", "היא", "פקידה", "נמי", "עיוני", "בעלמא", "היא"]) ∧
    (decisive a = decisive b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FourSeasonsOfJudgment
