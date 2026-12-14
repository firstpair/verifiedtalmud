import VerifiedTalmud.Catalog
/-! 50b:5–6. The first flag marks the exploited party, the second a disparity above a sixth; with exactly a sixth only the exploited party retracts, above a sixth both may. For Rabbi Tarfon the exploited party may retract all day, instead of only for the time it takes to show a merchant or a relative. -/
namespace Talmud.SixthAndMoreThanASixth
open Catalog

def paragraph5 : List String := ["איבעיא", "להו", "בטול", "מקח", "לרבנן", "לעולם", "חוזר", "או", "דלמא", "בכדי", "שיראה", "לתגר", "או", "לקרובו", "ואם", "תמצא", "לומר", "בכדי", "שיראה", "לתגר", "או", "לקרובו", "מה", "איכא", "בין", "שתות", "ליתר", "על", "שתות", "איכא", "דאילו", "שתות", "מי", "שנתאנה", "חוזר", "ואילו", "יתר", "על", "שתות", "שניהם", "חוזרין"]
def paragraph6 : List String := ["מאי", "ת\"ש", "חזרו", "לדברי", "חכמים", "אי", "אמרת", "בשלמא", "בטול", "מקח", "לרבנן", "בכדי", "שיראה", "לתגר", "או", "לקרובו", "ולר'", "טרפון", "כל", "היום", "משום", "הכי", "חזרו", "אלא", "אי", "אמרת", "בטול", "מקח", "לרבנן", "לעולם", "חוזר", "אמאי", "חזרו", "בדרבי", "טרפון", "ניחא", "להו", "טפי", "דקא", "משוי", "להו", "אונאה", "כל", "היום", "ותו", "לא"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayRetract (exploited moreThanSixth : Bool) := moreThanSixth || exploited
abbrev retractWindow (followsTarfon : Bool) (wholeDay showingTime : Nat) : Nat := if followsTarfon then wholeDay else showingTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 57).take 4 = ["ולר'", "טרפון", "כל", "היום"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 30).take 11 = ["דאילו", "שתות", "מי", "שנתאנה", "חוזר", "ואילו", "יתר", "על", "שתות", "שניהם", "חוזרין"]) ∧
    (mayRetract e true = true ∧ mayRetract e false = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d s : Nat) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 57).take 4 = ["ולר'", "טרפון", "כל", "היום"]) ∧
    (retractWindow true d s = d) := by
  refine ⟨by decide, ?_⟩
  simp [retractWindow]

end Talmud.SixthAndMoreThanASixth
