import VerifiedTalmud.Catalog
/-! 68b:1–3. What a worker idle from his own labor would accept; for great effort the full idle wage is due. From the buyer alone one might say a shopkeeper, whose effort is small, is paid by a token, even one dried fig; both cases are needed. -/
namespace Talmud.IdleLaborerWage
open Catalog

def paragraph1 : List String := ["אמר", "אביי", "כפועל", "בטל", "של", "אותה", "מלאכה", "דבטל", "מינה"]
def paragraph2 : List String := ["וצריכא", "דאי", "תנא", "חנוני", "חנוני", "הוא", "דסגי", "ליה", "כפועל", "בטל", "משום", "דלא", "נפיש", "טרחיה", "אבל", "מעות", "ליקח", "בהן", "פירות", "דנפיש", "טרחיה", "אימא", "לא", "סגי", "ליה", "כפועל", "בטל"]
def paragraph3 : List String := ["ואי", "תנא", "מעות", "ליקח", "בהן", "פירות", "הוה", "אמינא", "התם", "הוא", "דבעי", "כפועל", "בטל", "משום", "דנפיש", "טרחיה", "אבל", "חנוני", "דלא", "נפיש", "טרחיה", "אימא", "סגי", "ליה", "במשהו", "בעלמא", "דאפילו", "לא", "טבל", "עמו", "אלא", "בציר", "ולא", "אכל", "עמו", "אלא", "גרוגרת", "אחת", "זהו", "שכרו", "צריכא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev fullWage (effortGreat tokenSuffices : Bool) : Bool := effortGreat || !tokenSuffices

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 5 = ["כפועל", "בטל", "של", "אותה", "מלאכה"]) ∧
    (fullWage true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (e : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 68).take 8 = ["ולא", "אכל", "עמו", "אלא", "גרוגרת", "אחת", "זהו", "שכרו"]) ∧
    (fullWage false true = false ∧ fullWage e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.IdleLaborerWage
