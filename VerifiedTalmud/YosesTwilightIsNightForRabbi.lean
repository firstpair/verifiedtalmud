import VerifiedTalmud.Catalog
/-! 53a:8. The first flag marks the period Rabbi Yose calls twilight, the second Rabbi’s view. For Rabbi it counts as night. The first flag marks an examination, the second that the sighting was at twilight. If she examined herself she is pure. -/
namespace Talmud.YosesTwilightIsNightForRabbi
open Catalog

def words : List String := ["אלמא", "בין", "השמשות", "דר'", "יוסי", "לרבי", "ליליא", "הוא", "אימא", "סיפא", "ודברי", "חכמים", "כשבדקה", "מאי", "בדקה"]

abbrev isNight (yoseTwilight rabbiView : Bool) : Bool := yoseTwilight && rabbiView
abbrev rabbisPure (examined twilight : Bool) : Bool := examined || !twilight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["דר'", "יוסי"]) else
  if p = «rabi» then decide ((words.drop 5).take 1 = ["לרבי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 8 = ["אלמא", "בין", "השמשות", "דר'", "יוסי", "לרבי", "ליליא", "הוא"]) ∧
    (isNight true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 10).take 3 = ["ודברי", "חכמים", "כשבדקה"]) ∧
    (rabbisPure true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.YosesTwilightIsNightForRabbi
