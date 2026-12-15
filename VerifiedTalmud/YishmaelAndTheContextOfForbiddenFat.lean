import VerifiedTalmud.Catalog
/-! 4a:19–20. Compare a bare universal reading with one restricted by context. Limit domestic to the three livestock kinds under discussion. On Yishmael’s reasoning the context selects the domestic kinds even without explicit enumeration. Other potential functions of repetition remain open. -/
namespace Talmud.YishmaelAndTheContextOfForbiddenFat
open Catalog

def paragraph19 : List String := ["שפיר", "קא\"ל", "אלא", "לעולם", "טעמא", "דרבי", "ישמעאל", "כדאמרינן", "מעיקרא", "דאם", "כן", "נכתוב", "כל", "חלב", "ולישתוק", "מאי", "אמרת", "האי", "דכתב", "שור", "וכשב", "ועז", "למשרי", "חלב", "חיה"]
def paragraph20 : List String := ["הא", "כי", "כתב", "קרא", "בעניינא", "דקדשים", "ודבר", "למד", "מעניינו"]

def words : List String := paragraph19 ++ paragraph20
abbrev inScope (context domestic : Bool) := !context || domestic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 5).take 2 = ["דרבי", "ישמעאל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 4 = ["נכתוב", "כל", "חלב", "ולישתוק"] ∧
     (words.drop 22).take 3 = ["למשרי", "חלב", "חיה"]) ∧
    (inScope c false = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 5 = ["בעניינא", "דקדשים", "ודבר", "למד", "מעניינו"]) ∧
    (inScope true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YishmaelAndTheContextOfForbiddenFat
