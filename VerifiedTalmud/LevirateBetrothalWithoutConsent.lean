import VerifiedTalmud.Catalog
/-! 19b:6–7. The first flag takes Rabbi’s view, the second says she consented. Rabbi says he acquires her; the Rabbis say he does not. Rabbi learns levirate betrothal from levirate intercourse, which acquires even against her will; the Rabbis learn it from ordinary betrothal, which needs consent. The first flag says the source is levirate marriage, the second that the act is intercourse. -/
namespace Talmud.LevirateBetrothalWithoutConsent
open Catalog

def paragraph6 : List String := ["אלא", "עמד", "מדעתה", "ולא", "הספיק", "מדעתה", "אלא", "בעל", "כרחה", "ודלא", "כרבי", "דתניא", "העושה", "מאמר", "ביבמתו", "שלא", "מדעתה", "ר'", "אומר", "קנה", "וחכ\"א", "לא", "קנה"]
def paragraph7 : List String := ["מ\"ט", "דר'", "גמר", "מביאה", "דיבמה", "מה", "ביאה", "דיבמה", "בעל", "כרחה", "אף", "קדושין", "דיבמה", "בעל", "כרחה", "ורבנן", "גמרי", "מקדושין", "דעלמא", "מה", "קדושין", "דעלמא", "מדעתה", "אף", "קדושין", "דיבמה", "מדעתה"]

def words : List String := paragraph6 ++ paragraph7
abbrev acquiresByMaamar (rabbiView consent : Bool) : Bool := rabbiView || consent
abbrev againstWillValid (learnsFromYibbum isIntercourse : Bool) : Bool := isIntercourse || learnsFromYibbum

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 3 = ["ודלא", "כרבי", "דתניא"]) else
  false

theorem textualCase (c r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 12).take 5 = ["העושה", "מאמר", "ביבמתו", "שלא", "מדעתה"]) ∧
    (acquiresByMaamar true c = true ∧ acquiresByMaamar false false = false ∧ acquiresByMaamar r true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 28).take 10 = ["מה", "ביאה", "דיבמה", "בעל", "כרחה", "אף", "קדושין", "דיבמה", "בעל", "כרחה"]) ∧
    (againstWillValid true false = true ∧ againstWillValid false false = false ∧ againstWillValid l true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LevirateBetrothalWithoutConsent
