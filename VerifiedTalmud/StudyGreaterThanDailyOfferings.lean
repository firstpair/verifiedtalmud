import VerifiedTalmud.Catalog
/-! 63b:6–7. The flags record that the Ark and the Divine Presence rest in their places. Whenever either is away from its place, relations are forbidden. The first flag marks neglect of Torah study that night, the second neglect of the daily offering of the afternoon. The angel came for the study, not for the offering, so study is greater. -/
namespace Talmud.StudyGreaterThanDailyOfferings
open Catalog

def paragraph6 : List String := ["וגמירי", "דכל", "זמן", "שארון", "ושכינה", "שרויין", "שלא", "במקומן", "אסורין", "בתשמיש", "המטה"]
def paragraph7 : List String := ["א\"ר", "שמואל", "בר", "איניא", "משמיה", "דרב", "גדול", "תלמוד", "תורה", "יותר", "מהקרבת", "תמידין", "דאמר", "ליה", "עתה", "באתי"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbidden (arkInPlace presenceInPlace : Bool) : Bool := !(arkInPlace && presenceInPlace)
abbrev rebuked (neglectedStudy neglectedOffering : Bool) : Bool := neglectedStudy

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-inaya» then decide ((words.drop 12).take 3 = ["שמואל", "בר", "איניא"]) else
  if p = «rav» then decide ((words.drop 15).take 2 = ["משמיה", "דרב"]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rebbi-samuel-b-inaya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["שלא", "במקומן", "אסורין", "בתשמיש", "המטה"]) ∧
    (forbidden a p = false ↔ a = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (o : Bool) :
    (inPassage «rebbi-samuel-b-inaya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 17).take 6 = ["גדול", "תלמוד", "תורה", "יותר", "מהקרבת", "תמידין"]) ∧
    (rebuked true o = true ∧ rebuked false true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.StudyGreaterThanDailyOfferings
