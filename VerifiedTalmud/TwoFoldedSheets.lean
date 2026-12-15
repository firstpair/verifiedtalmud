import VerifiedTalmud.Catalog
/-! 24b:6–7. The lower sheet is impure with impurity of treading and also by contact with the upper sheet, which is itself impure with treading: one of each, two in all. The first flag marks that the two impurities arrive together, the second that the second one comes later and is light; for the sheets they arrive together, so both take effect whatever the second flag, and the meal offering, where they come one after the other, stays in doubt. -/
namespace Talmud.TwoFoldedSheets
open Catalog

def paragraph6 : List String := ["אלא", "מסיפא", "מודה", "רבי", "יוסי", "בשני", "סדינין", "המקופלין", "ומונחין", "זה", "על", "זה", "וישב", "זב", "עליהן", "שהעליון", "טמא", "מדרס", "והתחתון", "טמא", "מדרס", "ומגע", "מדרס", "ואמאי", "לימא", "שבע", "ליה", "טומאה"]
def paragraph7 : List String := ["התם", "בבת", "אחת", "הכא", "בזה", "אחר", "זה"]

def words : List String := paragraph6 ++ paragraph7
abbrev lowerSheetImpurities (treading contactWithTreading : Nat) := treading + contactWithTreading
abbrev bothTakeEffect (simultaneous lighterSecond : Bool) := simultaneous || !lighterSecond

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 3 = ["מודה", "רבי", "יוסי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 5 = ["והתחתון", "טמא", "מדרס", "ומגע", "מדרס"]) ∧
    (a = 1 → b = 1 → lowerSheetImpurities a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold lowerSheetImpurities
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 28).take 7 = ["התם", "בבת", "אחת", "הכא", "בזה", "אחר", "זה"]) ∧
    (bothTakeEffect true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoFoldedSheets
