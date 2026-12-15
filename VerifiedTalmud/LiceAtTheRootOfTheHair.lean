import VerifiedTalmud.Catalog
/-! 39a:6–9. First flag: hair grows from below; second: the louse is alive. If hair grew from above, a louse would stay at the root; if from below, only a live louse moves back down to it, so the live louse proves nothing. A dead louse is found at the tip, which fits growth from below; the Gemara answers that a dead louse, having no strength, slips toward the tip. -/
namespace Talmud.LiceAtTheRootOfTheHair
open Catalog

def paragraph6 : List String := ["ת\"ש", "מהא", "אינבא", "חיה", "דקאים", "בעיקבא", "דבינתא", "ואי", "סלקא", "דעתך", "מלתחת", "רבי", "ברישא", "דבינתא", "בעי", "למיקם", "לעולם", "מלתחת", "רבי", "ואגב", "חיותא", "נחית", "ואזיל", "אינבא"]
def paragraph7 : List String := ["ת\"ש", "אינבא", "מתה", "ברישא", "דבינתא", "ואי", "סלקא", "דעתך", "מלעיל", "רבי", "בעיקבא", "דבינתא", "בעי", "למיקם", "התם", "נמי", "משום", "דלית", "בה", "חילא", "שרוגי", "שריגא", "ואזיל"]
def paragraph8 : List String := ["תא", "שמע", "מבלורית", "דכושיים", "דבתר", "דמגדלין", "לה", "רפיא", "מלתחת", "התם", "נמי", "איידי", "דקמטא", "היא", "משיכבא", "דרפיא"]
def paragraph9 : List String := ["תא", "שמע", "מסקרתא", "דרפי", "עמרא", "מלתחת", "ותניא", "ותו", "כד", "צבעי", "סביא", "דיקנהון", "חוורן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev atRoot (growsFromBelow alive : Bool) : Bool := !growsFromBelow || alive

theorem textualCase (b a : Bool) :
    ((words.drop 2).take 5 = ["אינבא", "חיה", "דקאים", "בעיקבא", "דבינתא"]) ∧
    (atRoot b true = true ∧ atRoot false a = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem consequence (g : Bool) :
    ((words.drop 25).take 4 = ["אינבא", "מתה", "ברישא", "דבינתא"]) ∧
    (atRoot true false = false ∧ atRoot g true = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LiceAtTheRootOfTheHair
