import VerifiedTalmud.Catalog
/-! 53b:8–12. For altar and maintenance property, distinguish replacement of the existing sanctity from a valuation dedication or a declaration of restricted property. These latter acts need not replace the first designation. Test the rejected view that ordinary exposure to tithing survives prior consecration. Track only the additional prohibitions against redemption and sale attributable to tithe. -/
namespace Talmud.DoesTithingAddASecondSanctity
open Catalog

def paragraph8 : List String := ["ואימא", "הכי", "נמי", "(ויקרא", "כז,", "ט)", "יהיה", "קדש", "אמר", "רחמנא", "ולא", "שכבר", "קדוש"]
def paragraph9 : List String := ["טעמא", "דכתב", "רחמנא", "יהיה", "קדש", "הא", "לאו", "הכי", "הוה", "אמינא", "חיילא", "קדושת", "מעשר", "עילויהו", "השתא", "קדושה", "חמורה", "אקדושה", "קלה", "לא", "חיילא", "קדושה", "קלה", "אקדושה", "קלה", "מיבעיא"]
def paragraph10 : List String := ["מאי", "היא", "דתנן", "אחד", "קדשי", "מזבח", "ואחד", "קדשי", "בדק", "הבית", "אין", "משנין", "אותם", "מקדושה", "לקדושה", "אבל", "מקדישין", "אותו", "הקדש", "עילוי", "ומחרימין", "אותו"]
def paragraph11 : List String := ["מהו", "דתימא", "התם", "דכל", "בהמה", "לאו", "לעולה", "קיימא", "אבל", "הכא", "דכל", "בהמה", "למעשר", "קיימא", "אע\"ג", "דאקדשה", "לא", "פקע", "איסורא", "דמעשר", "מינה"]
def paragraph12 : List String := ["למאי", "נפקא", "מינה", "(ויקרא", "כז", "כח)", "בלא", "יגאל", "ובלא", "ימכר", "קמ\"ל:"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
inductive Change where
  | replace | assess | dedicate
  deriving DecidableEq
def permitted (already : Bool) (c : Change) := !already || c != .replace
def additional (already normalCandidate explicitBar : Bool) := already && normalCandidate && !explicitBar
def prohibitions (extra : Bool) := (extra, extra)

theorem textualCase (c : Change) :
    ((words.drop 6).take 7 = ["יהיה", "קדש", "אמר", "רחמנא", "ולא", "שכבר", "קדוש"] ∧
     (words.drop 28).take 6 = ["קדושה", "חמורה", "אקדושה", "קלה", "לא", "חיילא"] ∧
     (words.drop 49).take 12 = ["אין", "משנין", "אותם", "מקדושה", "לקדושה", "אבל", "מקדישין", "אותו", "הקדש", "עילוי", "ומחרימין", "אותו"]) ∧
    (permitted true c ≠ permitted false c ↔ c = .replace) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (old candidate : Bool) :
    ((words.drop 64).take 5 = ["דכל", "בהמה", "לאו", "לעולה", "קיימא"] ∧
     (words.drop 71).take 4 = ["דכל", "בהמה", "למעשר", "קיימא"] ∧
     (words.drop 77).take 5 = ["לא", "פקע", "איסורא", "דמעשר", "מינה"] ∧
     (words.drop 88).take 5 = ["בלא", "יגאל", "ובלא", "ימכר", "קמ\"ל:"]) ∧
    (prohibitions (additional old candidate true) = (false, false) ∧ (prohibitions (additional old candidate false) = (true, true) ↔ old = true ∧ candidate = true)) := by
  refine ⟨by decide, ?_⟩
  cases old <;> cases candidate <;> decide

end Talmud.DoesTithingAddASecondSanctity
