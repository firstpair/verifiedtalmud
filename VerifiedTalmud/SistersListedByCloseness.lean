import VerifiedTalmud.Catalog
/-! 3a:4–5. The first flag marks a case derived by exegesis, the second that it is taught together with the prohibition of sisters. A case dear to the tanna for its exegesis would come last, but the wife’s sister is taught where the sisters are discussed. The tanna orders the list by closeness and begins with three women related to the man himself: his daughter, his daughter’s daughter and his son’s daughter. -/
namespace Talmud.SistersListedByCloseness
open Catalog

def paragraph4 : List String := ["השתא", "דאמרת", "כל", "מלתא", "דאתיא", "מדרשא", "חביבא", "ליה", "ליתני", "לאחות", "אשה", "לבסוף", "איידי", "דאיירי", "באיסור", "אחוותא", "תנא", "אחות", "אשתו"]
def paragraph5 : List String := ["וליתנייא", "להאי", "בבא", "לבסוף", "אלא", "תנא", "קורבי", "קורבי", "נקט", "תנא", "בתו", "ובת", "בתו", "ובת", "בנו", "דקרובי", "עצמו"]

def words : List String := paragraph4 ++ paragraph5
abbrev placedLast (fromExegesis groupedWithSisters : Bool) := fromExegesis && !groupedWithSisters
abbrev ownRelatives : List String := ["daughter", "daughter’s daughter", "son’s daughter"]

theorem textualCase (g : Bool) :
    ((words.drop 2).take 6 = ["כל", "מלתא", "דאתיא", "מדרשא", "חביבא", "ליה"]) ∧
    (placedLast true false = true ∧ placedLast true true = false ∧ placedLast false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    ((words.drop 28).take 8 = ["תנא", "בתו", "ובת", "בתו", "ובת", "בנו", "דקרובי", "עצמו"]) ∧
    (ownRelatives.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SistersListedByCloseness
