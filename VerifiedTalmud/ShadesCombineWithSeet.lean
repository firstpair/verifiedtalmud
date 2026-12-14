import VerifiedTalmud.Catalog
/-! 6a:5–7. The first flag says every shade combines with a se’et; the second that the two marks are of one family, a primary mark and its secondary. On the suggestion any two combine. Perhaps only a se’et with its secondary and a baheret with its secondary combine. Without the first flag, combination depends on the family. -/
namespace Talmud.ShadesCombineWithSeet
open Catalog

def paragraph5 : List String := ["ואילו", "מסיד", "היכל", "ולמעלה", "לא", "קאמר"]
def paragraph6 : List String := ["מדלא", "אמר", "ליה", "ש\"מ", "דשמיע", "ליה", "לר'", "עקיבא", "דאמר", "כולהו", "לבהדי", "שאת", "מצטרפין"]
def paragraph7 : List String := ["ודלמא", "שאת", "ותולדתה", "בהרת", "ותולדתה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev combines (allWithSeet sameFamily : Bool) := allWithSeet || sameFamily

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 3 = ["עקיבא", "דאמר", "כולהו"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 4 = ["כולהו", "לבהדי", "שאת", "מצטרפין"]) ∧
    (combines true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 5 = ["ודלמא", "שאת", "ותולדתה", "בהרת", "ותולדתה"]) ∧
    (combines false f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ShadesCombineWithSeet
