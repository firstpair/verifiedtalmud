import VerifiedTalmud.Catalog
/-! 6b:1–2. Asked. Impurity. -/
namespace Talmud.ForTheirImpurity
open Catalog

def paragraph1 : List String := ["אלא", "לאו", "לטבילתן"]
def paragraph2 : List String := ["לא", "לעולם", "לטומאתן", "סיפא", "אצטריכא", "ליה", "אלא", "שחמור", "ממנו", "בועל", "נדה", "שמטמא", "משכב", "ומושב", "בטומאה", "קלה", "לטמא", "אוכלין", "ומשקין"]

def words : List String := paragraph1 ++ paragraph2
abbrev impurity5639 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אלא", "לאו", "לטבילתן"]) ∧
    (impurity5639 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["לא", "לעולם", "לטומאתן"]) ∧
    (impurity5639 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForTheirImpurity
