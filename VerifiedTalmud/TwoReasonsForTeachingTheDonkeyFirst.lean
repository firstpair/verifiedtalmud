import VerifiedTalmud.Catalog
/-! 13a:12. Hanina supplies the background to the affection account. Both here and at Bekhorot 5b the short name leaves the patronymic unresolved. The alternative appeals to brevity. Hold exactly one premise true. Both explanations can support the same priority. The text offers alternatives without ranking them. -/
namespace Talmud.TwoReasonsForTeachingTheDonkeyFirst
open Catalog

def words : List String := ["אמרי", "במערבא", "איבעית", "אימא", "איידי", "דחביבא", "ליה", "כדרבי", "חנינא", "ואי", "בעית", "אימא", "איידי", "דזוטרן", "מיליה", "דבהמה", "טמאה", "פסיק", "ושדי", "לה"]

abbrev explains (affectionAccount dear brief : Bool) := if affectionAccount then dear else brief

theorem textualCase (a : Bool) :
    ((words.drop 4).take 5 = ["איידי", "דחביבא", "ליה", "כדרבי", "חנינא"] ∧
     (words.drop 12).take 5 = ["איידי", "דזוטרן", "מיליה", "דבהמה", "טמאה"]) ∧
    (explains a a (!a) = true ∧ explains (!a) a (!a) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (d b : Bool) :
    ((words.drop 2).take 2 = ["איבעית", "אימא"] ∧
     (words.drop 9).take 3 = ["ואי", "בעית", "אימא"]) ∧
    ((explains true d b = true ∧ explains false d b = true) ↔ d = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

end Talmud.TwoReasonsForTeachingTheDonkeyFirst
