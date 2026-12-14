import VerifiedTalmud.Catalog
/-! 85a:2–3. May a son be the court’s agent to flog or curse his father? The flags mark acting as agent of the court and the precedence of Heaven’s honor. Another may flog only because Heaven’s honor comes first; so too a son, as the court’s agent, may do it. -/
namespace Talmud.SonAsTheCourtsAgent
open Catalog

def paragraph2 : List String := ["בעו", "מיניה", "מרב", "ששת", "בן", "מהו", "שיעשה", "שליח", "לאביו", "להכותו", "ולקללו"]
def paragraph3 : List String := ["א\"ל", "ואחר", "מי", "התירו", "אלא", "כבוד", "שמים", "עדיף", "הכא", "נמי", "כבוד", "שמים", "עדיף"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayStrike (agentOfCourt heavenFirst : Bool) := agentOfCourt && heavenFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 0).take 4 = ["בעו", "מיניה", "מרב", "ששת"]) else
  false

theorem textualCase (a h : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 4).take 7 = ["בן", "מהו", "שיעשה", "שליח", "לאביו", "להכותו", "ולקללו"]) ∧
    (mayStrike a h = true ↔ a = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases h <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 16).take 8 = ["כבוד", "שמים", "עדיף", "הכא", "נמי", "כבוד", "שמים", "עדיף"]) ∧
    (mayStrike true true = true ∧ mayStrike false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonAsTheCourtsAgent
