import VerifiedTalmud.Catalog
/-! 21b:24–25. The flags mark being worthy and being preceded by Moses. Ezra was worthy, but Moses came first. Going up (Exodus 19:3 and Ezra 7:6) and teaching statutes and ordinances (Deuteronomy 4:14 and Ezra 7:10). -/
namespace Talmud.EzraWorthyToGiveTorah
open Catalog

def paragraph24 : List String := ["תניא", "רבי", "יוסי", "אומר", "ראוי", "היה", "עזרא", "שתינתן", "תורה", "על", "ידו", "לישראל", "אילמלא", "(לא)", "קדמו", "משה", "במשה", "הוא", "אומר", "(שמות", "יט,", "ג)", "ומשה", "עלה", "אל", "האלהים", "בעזרא", "הוא", "אומר", "(עזרא", "ז,", "ו)", "הוא", "עזרא", "עלה", "מבבל", "מה", "עלייה", "האמור", "כאן", "תורה", "אף", "עלייה", "האמור", "להלן", "תורה"]
def paragraph25 : List String := ["במשה", "הוא", "אומר", "(דברים", "ד,", "יד)", "ואותי", "צוה", "ה'", "בעת", "ההיא", "ללמד", "אתכם", "חקים", "ומשפטים", "בעזרא", "הוא", "אומר", "(עזרא", "ז,", "י)", "כי", "עזרא", "הכין", "לבבו", "לדרוש", "את", "תורת", "ה'", "(אלהיו)", "ולעשות", "וללמד", "בישראל", "חוק", "ומשפט", "ואף", "על", "פי", "שלא", "ניתנה", "תורה", "על", "ידו", "נשתנה", "על", "ידו", "הכתב", "שנאמר"]

def words : List String := paragraph24 ++ paragraph25
abbrev givesTorah (worthy precededByMoses : Bool) : Bool := worthy && !precededByMoses
abbrev parallels (ascent teaching : Nat) : Nat := ascent + teaching

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["תניא", "רבי", "יוסי", "אומר"]) else
  if p = «ezra» then decide ((words.drop 4).take 3 = ["ראוי", "היה", "עזרא"]) else
  if p = «moses» then decide ((words.drop 14).take 2 = ["קדמו", "משה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ezra» = true ∧
     inPassage «moses» = true ∧
     (words.drop 4).take 8 = ["ראוי", "היה", "עזרא", "שתינתן", "תורה", "על", "ידו", "לישראל"]) ∧
    (givesTorah true p = !p ∧ givesTorah false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a t : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «ezra» = true ∧
     inPassage «moses» = true ∧
     (words.drop 57).take 4 = ["ללמד", "אתכם", "חקים", "ומשפטים"] ∧
     (words.drop 77).take 4 = ["וללמד", "בישראל", "חוק", "ומשפט"]) ∧
    (a = 1 → t = 1 → parallels a t = 2) := by
  refine ⟨by decide, ?_⟩
  unfold parallels
  omega

end Talmud.EzraWorthyToGiveTorah
