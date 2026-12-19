import VerifiedTalmud.Catalog
/-! 28a:24–25. The Mishnah leaves spontaneous growth as a reminder of the ruined synagogue. The relation records only prohibitions mentioned in these two clauses. The following list begins with eating and drinking. It continues beyond this paragraph. -/
namespace Talmud.RuinsAndReverence
open Catalog

def paragraph24 : List String := ["עלו", "בו", "עשבים", "לא", "יתלוש", "מפני", "עגמת", "נפש:"]
def paragraph25 : List String := ["גמ׳", "ת\"ר", "בתי", "כנסיות", "אין", "נוהגין", "בהן", "קלות", "ראש", "אין", "אוכלין", "בהן", "ואין", "שותין", "בהן"]

def words : List String := paragraph24 ++ paragraph25
inductive Setting where
  | ruin | synagogue
  deriving DecidableEq
inductive Act where
  | pluckGrass | eat | drink
  deriving DecidableEq
def mentionedBan : Setting → Act → Bool
  | .ruin, .pluckGrass => true
  | .synagogue, .eat | .synagogue, .drink => true
  | _, _ => false

theorem textualCase (a : Act) :
    ((words.drop 0).take 8 = ["עלו", "בו", "עשבים", "לא", "יתלוש", "מפני", "עגמת", "נפש:"]) ∧
    (mentionedBan .ruin a = true ↔ a = .pluckGrass) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Act) :
    ((words.drop 17).take 6 = ["אין", "אוכלין", "בהן", "ואין", "שותין", "בהן"]) ∧
    (mentionedBan .synagogue a = true ↔ a = .eat ∨ a = .drink) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RuinsAndReverence
