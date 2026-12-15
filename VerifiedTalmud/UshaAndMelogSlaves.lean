import VerifiedTalmud.Catalog
/-! 89b:11–14. The flags mark that the wife is the one who injured and that the Usha ordinance applies. In the first baraita the slave goes free through the wife, not through the husband. Same flags. One baraita is before the ordinance, when the wife’s act frees the slave; the other is after it, when neither frees him. Rava is cited for the third answer. -/
namespace Talmud.UshaAndMelogSlaves
open Catalog

def paragraph11 : List String := ["לימא", "תקנת", "אושא", "תנאי", "היא", "דתני", "חדא", "עבדי", "מלוג", "יוצאין", "בשן", "ועין", "לאשה", "אבל", "לא", "לאיש", "ותניא", "אידך", "לא", "לאיש", "ולא", "לאשה"]
def paragraph12 : List String := ["סברוה", "דכולי", "עלמא", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי", "מאי", "לאו", "בהא", "קא", "מיפלגי", "דמאן", "דאמר", "לאשה", "לית", "ליה", "תקנת", "אושא", "ומ\"ד", "לא", "לאיש", "ולא", "לאשה", "אית", "ליה", "תקנת", "אושא"]
def paragraph13 : List String := ["לא", "דכולי", "עלמא", "אית", "להו", "תקנת", "אושא", "אלא", "כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]
def paragraph14 : List String := ["ואי", "בעית", "אימא", "אידי", "ואידי", "לאחר", "תקנה", "ואית", "להו", "תקנת", "אושא", "אלא", "למאן", "דאמר", "לאשה", "ולא", "לאיש", "מאי", "טעמא", "כדרבא", "דאמר", "רבא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev goesFree (injurerIsWife ushaApplies : Bool) : Bool := injurerIsWife && !ushaApplies

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 85).take 3 = ["כדרבא", "דאמר", "רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 7).take 9 = ["עבדי", "מלוג", "יוצאין", "בשן", "ועין", "לאשה", "אבל", "לא", "לאיש"]) ∧
    (goesFree true false = true ∧ goesFree false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 60).take 6 = ["כאן", "קודם", "תקנה", "כאן", "לאחר", "תקנה"]) ∧
    (goesFree true true = false ∧ goesFree w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.UshaAndMelogSlaves
