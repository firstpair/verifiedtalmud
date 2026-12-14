import VerifiedTalmud.Catalog
/-! 90b:19–20. Distinguish a conclusion accepted under Rabbi Shimon HaTimni’s premise from Rabbi Akiva’s own endorsement. Model the conditional by material implication only. Fix the premise. Compare the truth of the conditional under opposite assignments to the conclusion. -/
namespace Talmud.AkivaInterlocutorPremise
open Catalog

def paragraph19 : List String := ["קתני", "מיהת", "אמר", "לו", "רבי", "עקיבא", "וכי", "בפני", "ב\"ד", "הכהו", "שיודעין", "כמה", "הכהו", "הא", "הכהו", "בפניהם", "עד", "נעשה", "דיין"]
def paragraph20 : List String := ["לדבריו", "דרבי", "שמעון", "התימני", "קאמר", "וליה", "לא", "סבירא", "ליה:"]

def words : List String := paragraph19 ++ paragraph20
abbrev conditionalClaim (premise claim : Bool) := !premise || claim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 5).take 1 = ["עקיבא"]) else
  if p = «shimon-hatimni» then decide ((words.drop 22).take 1 = ["התימני"]) else
  false

theorem textualCase (premise claim : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 13).take 6 = ["הא", "הכהו", "בפניהם", "עד", "נעשה", "דיין"] ∧
     (words.drop 19).take 5 = ["לדבריו", "דרבי", "שמעון", "התימני", "קאמר"]) ∧
    ((conditionalClaim premise claim = true ∧ claim = false) ↔ premise = false ∧ claim = false) := by
  refine ⟨by decide, ?_⟩
  cases premise <;> cases claim <;> decide

theorem consequence (premise : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-hatimni» = true ∧
     (words.drop 24).take 4 = ["וליה", "לא", "סבירא", "ליה:"]) ∧
    (conditionalClaim premise true ≠ conditionalClaim premise false ↔ premise = true) := by
  refine ⟨by decide, ?_⟩
  cases premise <;> decide

end Talmud.AkivaInterlocutorPremise
