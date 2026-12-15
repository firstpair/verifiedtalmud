import VerifiedTalmud.Catalog
/-! 27b:5–6. When the witnesses say they never signed any bill but the one of Yosef ben Shimon. The flags mark that testimony and a concern that names and witnesses coincide. One might worry that another bill happened to have the same names and the same witnesses; had that worry held, the bill would not be returned, and the mishna teaches that it is not a concern. -/
namespace Talmud.YirmeyahOnTheGetOfYosefBenShimon
open Catalog

def paragraph5 : List String := ["רבי", "ירמיה", "אמר", "כגון", "דקאמרי", "עדים", "מעולם", "לא", "חתמנו", "אלא", "על", "גט", "אחד", "של", "יוסף", "בן", "שמעון"]
def paragraph6 : List String := ["אי", "הכי", "מאי", "למימרא", "מהו", "דתימא", "ליחוש", "דלמא", "איתרמי", "שמא", "כשמא", "ועדים", "כעדים", "קמ\"ל"]

def words : List String := paragraph5 ++ paragraph6
abbrev returnGet (signedOnlyOne worryCoincidence : Bool) : Bool := signedOnlyOne && !worryCoincidence

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 0).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 11 = ["מעולם", "לא", "חתמנו", "אלא", "על", "גט", "אחד", "של", "יוסף", "בן", "שמעון"]) ∧
    (returnGet true false = true ∧ returnGet false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 23).take 7 = ["ליחוש", "דלמא", "איתרמי", "שמא", "כשמא", "ועדים", "כעדים"]) ∧
    (returnGet s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YirmeyahOnTheGetOfYosefBenShimon
