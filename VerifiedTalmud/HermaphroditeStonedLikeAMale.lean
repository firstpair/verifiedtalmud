import VerifiedTalmud.Catalog
/-! 82b:10–11. Rabbi Eliezer says one is liable to stoning for him as for a male, which by itself might suggest the first tanna is in doubt. The flag marks the first tanna; Rabbi Eliezer’s count is one place. Both treat him as a full male; one master holds stoning applies through both places, the other only as with a male. The number counts the places. -/
namespace Talmud.HermaphroditeStonedLikeAMale
open Catalog

def paragraph10 : List String := ["והא", "מדקתני", "סיפא", "רבי", "אליעזר", "אומר", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "כזכר", "מכלל", "דת\"ק", "ספוקי", "מספקא", "ליה"]
def paragraph11 : List String := ["בין", "למר", "בין", "למר", "מפשט", "פשיטא", "ליה", "איכא", "בינייהו", "סקילה", "משני", "מקומות", "דמר", "סבר", "חייבין", "עליו", "סקילה", "משני", "מקומות", "ומר", "סבר", "כזכר"]

def words : List String := paragraph10 ++ paragraph11
abbrev stoningPlaces (firstTanna : Bool) : Nat := if firstTanna then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 5 = ["אנדרוגינוס", "חייבין", "עליו", "סקילה", "כזכר"]) ∧
    (stoningPlaces false = 1 ∧ stoningPlaces true ≠ stoningPlaces false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 3 = ["סקילה", "משני", "מקומות"]) ∧
    (stoningPlaces true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HermaphroditeStonedLikeAMale
