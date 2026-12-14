import VerifiedTalmud.Catalog
/-! 174b:17–18. The first flag marks a marriage contract as opposed to an ordinary debt, the second an unconditional guarantor as opposed to a plain one. The agreed cases return a ruling and the disputed ones return none. The second flag records whether the debtor has property. The ruling binds the guarantor either way, except for a marriage contract. -/
namespace Talmud.GuarantorOfMarriageContract
open Catalog

def paragraph17 : List String := ["דאיתמר", "ערב", "דכתובה", "דברי", "הכל", "לא", "משתעבד", "קבלן", "דבעל", "חוב", "דברי", "הכל", "משתעבד", "קבלן", "דכתובה", "וערב", "דבעל", "חוב", "פליגי", "מר", "סבר", "אי", "אית", "ליה", "נכסי", "ללוה", "משתעבד", "אי", "לית", "ליה", "לא", "משתעבד", "ומר", "סבר", "בין", "אית", "ליה", "ובין", "לית", "ליה", "משתעבד"]
def paragraph18 : List String := ["והלכתא", "ערב", "בין", "אית", "ליה", "ובין", "לית", "ליה", "משתעבד", "בר", "מערב", "דכתובה", "דאע\"ג", "דאית", "ליה", "לבעל", "לא", "משתעבד", "מאי", "טעמא", "מצוה", "הוא", "דעבד", "ולאו", "מידי", "חסרה"]

def words : List String := paragraph17 ++ paragraph18
abbrev agreed (ketubah kablan : Bool) : Option Bool := if ketubah && !kablan then some false else if !ketubah && kablan then some true else none
abbrev bound (ketubah _hasAssets : Bool) := !ketubah

theorem textualCase (k c : Bool) :
    ((words.drop 1).take 12 = ["ערב", "דכתובה", "דברי", "הכל", "לא", "משתעבד", "קבלן", "דבעל", "חוב", "דברי", "הכל", "משתעבד"]) ∧
    (agreed k c = none ↔ k = c) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

theorem consequence (k a : Bool) :
    ((words.drop 41).take 12 = ["והלכתא", "ערב", "בין", "אית", "ליה", "ובין", "לית", "ליה", "משתעבד", "בר", "מערב", "דכתובה"]) ∧
    (bound k a = bound k (!a) ∧ (bound k a = true ↔ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases a <;> decide

end Talmud.GuarantorOfMarriageContract
