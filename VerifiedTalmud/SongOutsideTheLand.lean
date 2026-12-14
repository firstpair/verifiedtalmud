import VerifiedTalmud.Catalog
/-! 14a:7–8. The first flag marks the period after entry and the second a miracle inside the land. A true flag means the people remain servants of the foreign king. Rav Naḥman gives a different reason, that reading the scroll is its Hallel. -/
namespace Talmud.SongOutsideTheLand
open Catalog

def paragraph7 : List String := ["כדתניא", "עד", "שלא", "נכנסו", "ישראל", "לארץ", "הוכשרו", "כל", "ארצות", "לומר", "שירה", "משנכנסו", "ישראל", "לארץ", "לא", "הוכשרו", "כל", "הארצות", "לומר", "שירה"]
def paragraph8 : List String := ["רב", "נחמן", "אמר", "קרייתא", "זו", "הלילא", "רבא", "אמר", "בשלמא", "התם", "(תהלים", "קיג,", "א)", "הללו", "עבדי", "ה'", "ולא", "עבדי", "פרעה", "אלא", "הכא", "הללו", "עבדי", "ה'", "ולא", "עבדי", "אחשורוש", "אכתי", "עבדי", "אחשורוש", "אנן"]

def words : List String := paragraph7 ++ paragraph8
abbrev fit (entered inLand : Bool) := !entered || inLand
abbrev hallel (subject : Bool) := !subject

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 1 = ["נחמן"]) else
  if p = «rava» then decide ((words.drop 26).take 1 = ["רבא"]) else
  if p = «pharaoh» then decide ((words.drop 38).take 1 = ["פרעה"]) else
  if p = «ahasuerus» then decide ((words.drop 46).take 1 = ["אחשורוש"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 1).take 10 = ["עד", "שלא", "נכנסו", "ישראל", "לארץ", "הוכשרו", "כל", "ארצות", "לומר", "שירה"]) ∧
    (fit false l = true ∧ (fit true l = true ↔ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     inPassage «pharaoh» = true ∧
     inPassage «ahasuerus» = true ∧
     (words.drop 36).take 3 = ["ולא", "עבדי", "פרעה"] ∧
     (words.drop 47).take 4 = ["אכתי", "עבדי", "אחשורוש", "אנן"]) ∧
    (hallel s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SongOutsideTheLand
