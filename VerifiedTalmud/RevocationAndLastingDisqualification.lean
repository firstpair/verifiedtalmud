import VerifiedTalmud.Catalog
/-! 47a:7. For a branch previously disqualified by worship, without revocation neither view restores fitness. Keep Reish Lakish’s dilemma open. Removal of the present obstacle leaves the dispute about the earlier disqualification. -/
namespace Talmud.RevocationAndLastingDisqualification
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "באשירה", "שביטלה", "קמבעיא", "ליה", "יש", "דחוי", "אצל", "מצות", "או", "אין", "דחוי", "אצל", "מצות"]

abbrev fit1372 (permanent previouslyUnfit revoked : Bool) := revoked && !(permanent && previouslyUnfit)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 5).take 4 = ["באשירה", "שביטלה", "קמבעיא", "ליה"]) ∧
    (fit1372 p true false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (prior revoked : Bool) :
    (inPassage «rav-dimi» = true ∧
     (words.drop 9).take 9 = ["יש", "דחוי", "אצל", "מצות", "או", "אין", "דחוי", "אצל", "מצות"]) ∧
    (fit1372 true prior revoked ≠ fit1372 false prior revoked ↔ prior = true ∧ revoked = true) := by
  refine ⟨by decide, ?_⟩
  cases prior <;> cases revoked <;> decide

end Talmud.RevocationAndLastingDisqualification
