import VerifiedTalmud.Catalog
/-! 17b:4–5. The first flag marks Rabbi’s view, the second a rich subject of the vow. Rabbi goes by the obligation of the person who is the subject of the vow, so the level would follow him. The flags mark the verse’s exclusion, a rich vower and a rich leper. One might think a rich man who vowed for a poor leper brings the poor offering, following the leper; the verse teaches he brings the rich one. -/
namespace Talmud.PoorLeperAndRichVower
open Catalog

def paragraph4 : List String := ["ולרבי", "דאמר", "אומר", "אני", "אף", "בערכין", "כן", "אלמא", "אמר", "בתר", "חיובא", "דגברא", "אזלינן", "והא", "לא", "צריכא", "קרא", "למעוטי", "הוא", "למעוטי", "מאי"]
def paragraph5 : List String := ["למעוטי", "מצורע", "עני", "ומדירו", "עשיר", "סד\"א", "הואיל", "ואמר", "רבי", "בתר", "חיובא", "דגברא", "אזלינן", "קמ\"ל:"]

def words : List String := paragraph4 ++ paragraph5
abbrev followsSubject (rabbiView subjectRich : Bool) : Bool := rabbiView && subjectRich
abbrev bringsRich (verseExcludes vowerRich leperRich : Bool) : Bool := if verseExcludes then vowerRich else leperRich

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 28).take 2 = ["ואמר", "רבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 2).take 5 = ["אומר", "אני", "אף", "בערכין", "כן"]) ∧
    (followsSubject true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 21).take 5 = ["למעוטי", "מצורע", "עני", "ומדירו", "עשיר"]) ∧
    (bringsRich true true false = true ∧ bringsRich false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoorLeperAndRichVower
