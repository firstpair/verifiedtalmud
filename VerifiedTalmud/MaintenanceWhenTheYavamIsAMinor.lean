import VerifiedTalmud.Catalog
/-! 41b:17–18. Leave the assignment to Rav Aha and Ravina variable. Either ordering contains exactly one affirmative view. The first coordinate concerns the minor and the second the deceased husband’s estate. The ruling adopts the negative estate answer. -/
namespace Talmud.MaintenanceWhenTheYavamIsAMinor
open Catalog

def paragraph17 : List String := ["נפלה", "לפני", "יבם", "קטן", "(מאי)", "מיבם", "לית", "לה", "מבעל", "מאי"]
def paragraph18 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "אית", "לה", "וחד", "אמר", "לית", "לה", "והלכתא", "לית", "לה", "משמיא", "קנסוה"]

def words : List String := paragraph17 ++ paragraph18
abbrev views (aha : Bool) := (aha,!aha)
abbrev finalSources := (false,false)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 12).take 2 = ["רב", "אחא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 0).take 4 = ["נפלה", "לפני", "יבם", "קטן"] ∧
     (words.drop 10).take 13 = ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "אית", "לה", "וחד", "אמר", "לית", "לה"]) ∧
    ((views a).1 ≠ (views a).2 ∧ (views (!a)).1 = (views a).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 5).take 5 = ["מיבם", "לית", "לה", "מבעל", "מאי"] ∧
     (words.drop 23).take 3 = ["והלכתא", "לית", "לה"]) ∧
    (finalSources = (false, (views a).1 && (views a).2)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.MaintenanceWhenTheYavamIsAMinor
