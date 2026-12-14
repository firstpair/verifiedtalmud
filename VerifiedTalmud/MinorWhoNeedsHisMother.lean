import VerifiedTalmud.Catalog
/-! 28b:5–6. A true flag marks a minor who reached the age of training. The verse is treated as a mere support. A true flag marks a child who cleans himself. -/
namespace Talmud.MinorWhoNeedsHisMother
open Catalog

def paragraph5 : List String := ["אמר", "מר", "כל", "לרבות", "את", "הקטנים", "והתנן", "נשים", "ועבדים", "וקטנים", "פטורין", "מן", "הסוכה", "ל\"ק", "כאן", "בקטן", "שהגיע", "לחינוך", "כאן", "בקטן", "שלא", "הגיע", "לחינוך", "קטן", "שהגיע", "לחינוך", "מדרבנן", "הוא", "מדרבנן", "וקרא", "אסמכתא", "בעלמא", "הוא:"]
def paragraph6 : List String := ["קטן", "שאינו", "צריך", "לאמו", "כו'", "היכי", "דמי", "קטן", "שאינו", "צריך", "לאמו", "אמרי", "דבי", "ר'", "ינאי", "כל", "שנפנה", "ואין", "אמו", "מקנחתו", "רבי", "(שמעון)", "אומר", "כל", "שנעור", "משנתו", "ואינו", "קורא", "אמא", "[אמא]", "גדולים", "נמי", "קרו", "אלא", "(אימא)", "כל", "שנעור", "ואינו", "קורא", "אמא", "אמא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev biblical (trained : Bool) := false
abbrev rabbinic (trained : Bool) := trained
abbrev needsMother (cleansHimself : Bool) := !cleansHimself

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 47).take 3 = ["ינאי", "כל", "שנפנה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 23).take 5 = ["קטן", "שהגיע", "לחינוך", "מדרבנן", "הוא"]) ∧
    (biblical t = false ∧ (rabbinic t = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 48).take 5 = ["כל", "שנפנה", "ואין", "אמו", "מקנחתו"]) ∧
    (needsMother c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MinorWhoNeedsHisMother
