import VerifiedTalmud.Catalog
/-! 74a:11. A true flag marks certain status and a false flag doubtful status for each party. The three prohibited combinations include both mixed orders. -/
namespace Talmud.CertainAndDoubtfulUnions
open Catalog

def words : List String := ["רבי", "אליעזר", "אומר", "ודאן", "בודאן", "מותר", "ודאן", "בספיקן", "וספיקן", "בודאן", "וספיקן", "בספיקן", "אסור", "ואלו", "הן", "הספיקות", "שתוקי", "אסופי", "וכותי"]

abbrev permitted (a b : Bool) := a && b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 3 = ["ודאן", "בודאן", "מותר"]) ∧
    (permitted a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 7 = ["ודאן", "בספיקן", "וספיקן", "בודאן", "וספיקן", "בספיקן", "אסור"]) ∧
    (permitted a b = permitted b a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CertainAndDoubtfulUnions
