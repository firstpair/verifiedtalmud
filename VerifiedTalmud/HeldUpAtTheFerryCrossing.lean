import VerifiedTalmud.Catalog
/-! 27b:2–3. First flag: he arrived in time; second: the hindrance was foreseeable. He did not come in time, so the divorce took effect. A ferry’s holdups are well known and could have been foreseen; the condition fixed thirty days. -/
namespace Talmud.HeldUpAtTheFerryCrossing
open Catalog

def paragraph2 : List String := ["מאי", "שנא", "מההוא", "דאמר", "להו", "אי", "לא", "אתינא", "מכאן", "עד", "תלתין", "יומין", "ליהוי", "גיטא", "אתא", "ופסקיה", "מעברא", "אמר", "להו", "חזו", "דאתאי", "חזו", "דאתאי", "ואמר", "שמואל", "לא", "שמיה", "מתייא", "אמאי", "והא", "מינס", "אניס"]
def paragraph3 : List String := ["דלמא", "אונסא", "דמיגליא", "שאני", "ומעברא", "מיגלי", "אונסיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev divorceStands (arrived foreseeable : Bool) : Bool := !arrived && foreseeable
abbrev graceDays : Nat := 30

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 24).take 1 = ["שמואל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 5 = ["ואמר", "שמואל", "לא", "שמיה", "מתייא"]) ∧
    (divorceStands false true = true ∧ divorceStands true f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 3 = ["ומעברא", "מיגלי", "אונסיה"]) ∧
    (graceDays = 30 ∧ (d < graceDays → d ≤ 29)) := by
  refine ⟨by decide, ?_⟩
  unfold graceDays
  omega

end Talmud.HeldUpAtTheFerryCrossing
