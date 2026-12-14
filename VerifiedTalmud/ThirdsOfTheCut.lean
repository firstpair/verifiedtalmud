import VerifiedTalmud.Catalog
/-! 19b:5–6. Each flag says whether that third of the cut was made properly. Only the two rulings in these paragraphs are recorded; other patterns are left open. The pattern is the reverse of the first. -/
namespace Talmud.ThirdsOfTheCut
open Catalog

def paragraph5 : List String := ["יתיב", "רבי", "אבא", "אחוריה", "דרב", "כהנא", "ויתיב", "רב", "כהנא", "קמיה", "דרב", "יהודה", "ויתיב", "וקאמר", "שחט", "שליש", "והגרים", "שליש", "ושחט", "שליש", "מהו", "א\"ל", "שחיטתו", "כשרה"]
def paragraph6 : List String := ["הגרים", "שליש", "ושחט", "שליש", "והגרים", "שליש", "מהו", "א\"ל", "שחיטתו", "פסולה"]

def words : List String := paragraph5 ++ paragraph6
abbrev ruling : Bool → Bool → Bool → Option Bool
  | true, false, true => some true
  | false, true, false => some false
  | _, _, _ => none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 3 = ["רבי", "אבא", "אחוריה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 7 = ["שחט", "שליש", "והגרים", "שליש", "ושחט", "שליש", "מהו"] ∧
     (words.drop 22).take 2 = ["שחיטתו", "כשרה"]) ∧
    (ruling a b c = some true ↔ a = true ∧ b = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 24).take 7 = ["הגרים", "שליש", "ושחט", "שליש", "והגרים", "שליש", "מהו"] ∧
     (words.drop 32).take 2 = ["שחיטתו", "פסולה"]) ∧
    (ruling a b c = some false ↔ a = false ∧ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.ThirdsOfTheCut
