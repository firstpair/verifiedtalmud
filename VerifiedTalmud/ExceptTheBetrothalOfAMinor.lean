import VerifiedTalmud.Catalog
/-! 85a:10–12. If the husband excludes the betrothal of a minor, who cannot marry her now but will be able to later, is the bill valid? The flags mark one fit for her now and one fit later. What will come to be counts: an exclusion of anyone who can marry her now or later invalidates the bill, so the bill is valid only when the excluded man can never marry her. -/
namespace Talmud.ExceptTheBetrothalOfAMinor
open Catalog

def paragraph10 : List String := ["בעא", "מיניה", "רבא", "מרב", "נחמן", "חוץ", "מקדושי", "קטן", "מהו", "מי", "אמרינן", "השתא", "מיהא", "לאו", "בר", "הויה", "הוא", "או", "דלמא", "אתי", "לכלל", "הויה"]
def paragraph11 : List String := ["א\"ל", "תניתוה", "קטנה", "מתגרשת", "בקידושי", "אביה"]
def paragraph12 : List String := ["אמאי", "והא", "בעינן", "ויצאה", "והיתה", "אלא", "אתיא", "לכלל", "הויה", "הכא", "נמי", "אתיא", "לכלל", "הויה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev divorceValid (fitNow fitLater : Bool) : Bool := !(fitNow || fitLater)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 3).take 2 = ["מרב", "נחמן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 5).take 4 = ["חוץ", "מקדושי", "קטן", "מהו"]) ∧
    (divorceValid n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 33).take 4 = ["אלא", "אתיא", "לכלל", "הויה"]) ∧
    (divorceValid n l = true ↔ n = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases l <;> decide

end Talmud.ExceptTheBetrothalOfAMinor
