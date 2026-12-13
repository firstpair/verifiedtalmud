import VerifiedTalmud.Catalog
/-! 62a:10. Only the necessary condition for certainty is used. -/
namespace Talmud.UncertainNazirWagers
open Catalog

def words : List String := ["אלא", "כי", "יפליא", "מיבעי", "ליה", "לכדרבי", "טרפון", "דתניא", "רבי", "יהודה", "אומר", "משום", "רבי", "טרפון", "אין", "אחד", "מהן", "נזיר", "לפי", "שלא", "ניתנה", "נזירות", "אלא", "להפלאה", "הניחא", "לרבי", "טרפון", "אלא", "לרבנן", "מאי", "איכא", "למימר"]

def admissible (p q : Person) (sure wins : Bool) := (p,q) = («rabbi-yehudah-b-ilai»,«rabbi-tarfon») ∧ sure = true ∧ wins = true
theorem noWinner (wins : Bool) : ¬ admissible «rabbi-yehudah-b-ilai» «rabbi-tarfon» false wins ∧
    (words.drop 14).take 4 = ["אין","אחד","מהן","נזיר"] := by
  exact ⟨by simp [admissible], by decide⟩
theorem plurality {ι : Type} (wins : ι → Bool) :
    ¬ ∃ i, admissible «rabbi-yehudah-b-ilai» «rabbi-tarfon» false (wins i) := by
  rintro ⟨i,h⟩
  exact (noWinner _).1 h

end Talmud.UncertainNazirWagers
