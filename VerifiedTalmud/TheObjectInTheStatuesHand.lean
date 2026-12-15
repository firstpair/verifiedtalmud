import VerifiedTalmud.Catalog
/-! 41a:8–9. Use false for the ordinary objects explicitly included under Rabban Shimon ben Gamliel. Reserve the symbolism question for Rav Ashi’s example. True for honors means the world is demeaned before the statue. False means the statue is demeaned. Preserve the unresolved question. -/
namespace Talmud.TheObjectInTheStatuesHand
open Catalog

def paragraph8 : List String := ["רבן", "שמעון", "בן", "גמליאל", "כו':", "תנא", "אפילו", "צרור", "אפי'", "קיסם"]
def paragraph9 : List String := ["בעי", "רב", "אשי", "תפש", "בידו", "צואה", "מהו", "מי", "אמרינן", "כ\"ע", "זילו", "באפיה", "כי", "צואה", "א\"ד", "הוא", "מיהו", "דזיל", "באפי", "כ\"ע", "כצואה", "תיקו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev forbiddenByObject (ambiguous honors : Bool) := !ambiguous || honors

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 10 = ["רבן", "שמעון", "בן", "גמליאל", "כו':", "תנא", "אפילו", "צרור", "אפי'", "קיסם"]) ∧
    (forbiddenByObject false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 7 = ["בעי", "רב", "אשי", "תפש", "בידו", "צואה", "מהו"] ∧
     (words.drop 25).take 7 = ["הוא", "מיהו", "דזיל", "באפי", "כ\"ע", "כצואה", "תיקו:"]) ∧
    (forbiddenByObject true h ≠ forbiddenByObject false h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheObjectInTheStatuesHand
