import VerifiedTalmud.Catalog
/-! 27a:11–13. The first flag marks the derivation from “keep My covenant,” the second a Jew left uncircumcised because his brothers died of circumcision; he qualifies only on that derivation. The first flag marks the derivation from “keep My covenant,” under which a woman is excluded; the second marks that she counts as circumcised, as the other derivation holds. -/
namespace Talmud.WhoMayCircumciseUnderEachVerse
open Catalog

def paragraph11 : List String := ["אלא", "איכא", "בינייהו", "ישראל", "שמתו", "אחיו", "מחמת", "מילה", "ולא", "מלוהו", "למ\"ד", "ואתה", "את", "בריתי", "תשמור", "איכא", "למאן", "דאמר", "המול", "ימול", "ליכא"]
def paragraph12 : List String := ["ולמ\"ד", "המול", "ימול", "ליכא", "והתנן", "קונם", "שאני", "נהנה", "ממולים", "אסור", "בערלי", "ישראל", "ומותר", "במולי", "עובדי", "כוכבים", "אלמא", "אע\"ג", "דלא", "מהילי", "כמאן", "דמהילי", "דמו"]
def paragraph13 : List String := ["אלא", "איכא", "בינייהו", "אשה", "למ\"ד", "ואתה", "את", "בריתי", "תשמור", "ליכא", "דאשה", "לאו", "בת", "מילה", "היא", "ולמ\"ד", "המול", "ימול", "איכא", "דאשה", "כמאן", "דמהילא", "דמיא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev uncircumcisedJewQualifies (covenantSource brothersDied : Bool) := covenantSource && brothersDied
abbrev womanQualifies (covenantSource womanCountsCircumcised : Bool) := !covenantSource && womanCountsCircumcised

theorem textualCase (c : Bool) :
    ((words.drop 3).take 7 = ["ישראל", "שמתו", "אחיו", "מחמת", "מילה", "ולא", "מלוהו"]) ∧
    (uncircumcisedJewQualifies c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w : Bool) :
    ((words.drop 44).take 4 = ["אלא", "איכא", "בינייהו", "אשה"]) ∧
    (womanQualifies false w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhoMayCircumciseUnderEachVerse
