import VerifiedTalmud.Catalog
/-! 133b:5–6. The flags mark disqualified consecrated meat and sale inside the house. It speaks of animals sold inside the house, since in the market they are sold openly. Rav Adda bar Ahava here is taken to be the later one, a contemporary of Rav Pappa. -/
namespace Talmud.MarkingDisqualifiedConsecratedMeat
open Catalog

def paragraph5 : List String := ["אמר", "מר", "ופסולי", "המוקדשין", "אין", "צריך", "לרשום", "אלמא", "מוכחא", "מלתא", "והא", "אנן", "תנן", "פסולי", "המוקדשין", "נמכרים", "באיטליז", "ונשחטים", "באיטליז", "ונשקלים", "בליטרא"]
def paragraph6 : List String := ["תרגמא", "רב", "אדא", "בר", "אהבה", "קמיה", "דרב", "פפא", "באותן", "הנמכרים", "בתוך", "הבית"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsSign (disqualifiedConsecrated soldAtHome : Bool) : Bool := !(disqualifiedConsecrated && soldAtHome)

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-ahavah-(ii)» then decide ((words.drop 25).take 1 = ["אהבה"]) else
  if p = «rav-pappa» then decide ((words.drop 28).take 1 = ["פפא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-adda-b-ahavah-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["ופסולי", "המוקדשין", "אין", "צריך", "לרשום"]) ∧
    (needsSign true h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-adda-b-ahavah-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 29).take 4 = ["באותן", "הנמכרים", "בתוך", "הבית"]) ∧
    (needsSign d true = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MarkingDisqualifiedConsecratedMeat
