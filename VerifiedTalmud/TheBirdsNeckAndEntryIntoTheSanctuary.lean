import VerifiedTalmud.Catalog
/-! 92b:11–12. Compare vessel and flesh readings with blood still in the neck. Assume disqualification here requires being brought inside. Treat invalidity when carried in as a proposed inference. The self-entry case alone fits either reading. -/
namespace Talmud.TheBirdsNeckAndEntryIntoTheSanctuary
open Catalog

def paragraph11 : List String := ["בעי", "רבי", "אבין", "חטאת", "העוף", "שהכניס", "דמה", "בצוארה", "בפנים", "מהו", "צוארה", "ככלי", "שרת", "דמי", "ומיפסיל"]
def paragraph12 : List String := ["או", "דלמא", "כצואר", "בהמה", "מדמה", "אמר", "רחמנא", "ולא", "בשרה", "ת\"ש", "פירכסה", "ונכנסה", "לפנים", "וחזרה", "כשירה", "הא", "הכניסה", "פסולה"]

def words : List String := paragraph11 ++ paragraph12
abbrev disqualified (vessel brought : Bool) := vessel && brought

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-(ravin)» then decide ((words.drop 1).take 2 = ["רבי", "אבין"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 0).take 3 = ["בעי", "רבי", "אבין"] ∧
     (words.drop 10).take 5 = ["צוארה", "ככלי", "שרת", "דמי", "ומיפסיל"] ∧
     (words.drop 15).take 4 = ["או", "דלמא", "כצואר", "בהמה"]) ∧
    (disqualified true b ≠ disqualified false b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-avin-(ravin)» = true ∧
     (words.drop 25).take 5 = ["פירכסה", "ונכנסה", "לפנים", "וחזרה", "כשירה"] ∧
     (words.drop 30).take 3 = ["הא", "הכניסה", "פסולה"]) ∧
    ((disqualified v false = false ∧ disqualified v true = true) ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.TheBirdsNeckAndEntryIntoTheSanctuary
