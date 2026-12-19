import VerifiedTalmud.Catalog
/-! 80a:21–22. Fix a minority of zavim now eligible for the second Pesaḥ. Initially attribute Rav Adda bar Ahava’s yes and Rav Huna’s no to permission versus override, without an independent rule of deferral. The alternative varies whether an impure communal offering itself sends absentees to the second Pesaḥ. This reproduces each answer without needing general permission. -/
namespace Talmud.SecondPesachAfterACommunalOverride
open Catalog

def paragraph21 : List String := ["ומ\"ד", "יש", "תשלומין", "לפסח", "הבא", "בטומאה", "קסבר", "טומאה", "הותרה", "בציבור"]
def paragraph22 : List String := ["אמרי", "לא", "דכולי", "עלמא", "טומאה", "דחויה", "בציבור", "ובהא", "פליגי", "מר", "סבר"]

def words : List String := paragraph21 ++ paragraph22
def context80ap19 : List String := ["רב", "הונא", "אמר", "אין", "תשלומין", "לפסח", "הבא", "בטומאה", "ורב", "אדא", "בר", "אהבה", "אמר", "יש", "תשלומין", "לפסח", "הבא", "בטומאה"]
def context80ap18 : List String := ["איתמר", "היו", "רובן", "טמאי", "מתים", "ומיעוטן", "זבין"]
def context80ap20 : List String := ["נימא", "בהא", "קמיפלגי", "דמאן", "דאמר", "אין", "תשלומין", "לפסח", "הבא", "בטומאה", "קסבר", "טומאה", "דחויה", "היא", "בציבור"]
def context80bp1 : List String := ["טהרה", "מדחיא", "טומאה", "לא", "מדחיא", "ומר", "סבר", "אפילו", "טומאה", "נמי", "מדחיא"]
def redress (pure permitted alsoDefers : Bool) := pure || permitted || alsoDefers
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context80ap19.drop 0).take 2 = ["רב", "הונא"]) else
  if p = «rav-adda-b-ahavah-(i)» then decide ((context80ap19.drop 8).take 4 = ["ורב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (pure : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 1).take 9 = ["יש", "תשלומין", "לפסח", "הבא", "בטומאה", "קסבר", "טומאה", "הותרה", "בציבור"]) ∧
    (((context80ap18.drop 1).take 6 = ["היו", "רובן", "טמאי", "מתים", "ומיעוטן", "זבין"] ∧ (context80ap19.drop 3).take 5 = ["אין", "תשלומין", "לפסח", "הבא", "בטומאה"] ∧ (context80ap20.drop 11).take 4 = ["טומאה", "דחויה", "היא", "בציבור"]) ∧ (redress pure true false ≠ redress pure false false ↔ pure = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases pure <;> decide

theorem consequence (pure defer : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-adda-b-ahavah-(i)» = true ∧
     (words.drop 12).take 9 = ["דכולי", "עלמא", "טומאה", "דחויה", "בציבור", "ובהא", "פליגי", "מר", "סבר"]) ∧
    (((context80ap18.drop 1).take 6 = ["היו", "רובן", "טמאי", "מתים", "ומיעוטן", "זבין"] ∧ (context80bp1.drop 0).take 11 = ["טהרה", "מדחיא", "טומאה", "לא", "מדחיא", "ומר", "סבר", "אפילו", "טומאה", "נמי", "מדחיא"]) ∧ (redress pure false defer = redress pure defer false ∧ (redress false false defer = true ↔ defer = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases pure <;> cases defer <;> decide

end Talmud.SecondPesachAfterACommunalOverride
