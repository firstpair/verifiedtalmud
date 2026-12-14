import VerifiedTalmud.Catalog
/-! 73b:2–4. Add the two periods named in the first mishna. The flag marks a matter of biblical force, such as vows. Abaye suggests the first mishna spoke only of rabbinic teruma. -/
namespace Talmud.TwelveMonthsSplit
open Catalog

def paragraph2 : List String := ["גמ׳", "אמר", "רבה", "ר\"א", "ומשנה", "ראשונה", "אמרו", "דבר", "אחד", "דתנן", "נותנין", "לבתולה", "י\"ב", "חדש", "לפרנס", "עצמה", "הגיע", "י\"ב", "חדש", "אוכלת", "משלו", "ואוכלת", "בתרומה", "אבל", "היבם", "אינו", "מאכיל", "בתרומה"]
def paragraph3 : List String := ["עשתה", "ששה", "חדשים", "בפני", "הבעל", "וששה", "חדשים", "בפני", "היבם", "ואפילו", "כולן", "בפני", "הבעל", "חסר", "יום", "א'", "או", "כולן", "בפני", "היבם", "חסר", "יום", "א'", "אינה", "אוכלת", "בתרומה", "זו", "משנה", "ראשונה", "ב\"ד", "של", "אחריהם", "אמרו", "אין", "האשה", "אוכלת", "בתרומה", "עד", "שתכנס", "לחופה"]
def paragraph4 : List String := ["א\"ל", "אביי", "דלמא", "לא", "היא", "עד", "כאן", "לא", "קא", "אשמעינן", "משנה", "ראשונה", "אלא", "למיכל", "בתרומה", "דרבנן", "אבל", "נדרים", "דאורייתא", "אימא", "לא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev firstMishnaApplies (biblical : Bool) := !biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 2 = ["אמר", "רבה"]) else
  if p = «abaye» then decide ((words.drop 69).take 1 = ["אביי"]) else
  false

theorem textualCase (h y : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 9 = ["עשתה", "ששה", "חדשים", "בפני", "הבעל", "וששה", "חדשים", "בפני", "היבם"]) ∧
    (h = 6 → y = 6 → h + y = 12) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 84).take 5 = ["אבל", "נדרים", "דאורייתא", "אימא", "לא"]) ∧
    (firstMishnaApplies b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwelveMonthsSplit
