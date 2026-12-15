import VerifiedTalmud.Catalog
/-! 96a:6–7. The flag marks the Egyptian Pesaḥ; the number is the days of the festival. The Egyptian Pesaḥ was eaten in one night, the later Pesaḥ applies all seven. The flag marks the Egyptian Pesaḥ, the number the day of the month. “This” lamb was taken from the tenth; the later lamb need not be. -/
namespace Talmud.PaschalLambOfEgyptAndOfGenerations
open Catalog

def paragraph6 : List String := ["מתני׳", "מה", "בין", "פסח", "מצרים", "לפסח", "דורות", "פסח", "מצרים", "מקחו", "מבעשור", "וטעון", "הזאה", "באגודת", "אזוב", "ועל", "המשקוף", "ועל", "שתי", "המזוזות", "ונאכל", "בחפזון", "בלילה", "אחד", "ופסח", "דורות", "נוהג", "כל", "שבעה:"]
def paragraph7 : List String := ["גמ׳", "מנא", "לן", "דכתיב", "(שמות", "יב,", "ג)", "דברו", "אל", "כל", "עדת", "ישראל", "לאמר", "בעשור", "לחדש", "הזה", "ויקחו", "זה", "מקחו", "מבעשור", "ואין", "פסח", "דורות", "מקחו", "מבעשור"]

def words : List String := paragraph6 ++ paragraph7
abbrev leavenBanDays (egypt : Bool) (feastDays : Nat) : Nat := if egypt then 1 else feastDays
abbrev takenOnTenth (egypt : Bool) (day : Nat) : Bool := !egypt || day == 10

theorem textualCase  :
    ((words.drop 20).take 8 = ["ונאכל", "בחפזון", "בלילה", "אחד", "ופסח", "דורות", "נוהג", "כל"]) ∧
    (leavenBanDays true 7 = 1 ∧ leavenBanDays false 7 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 8 = ["זה", "מקחו", "מבעשור", "ואין", "פסח", "דורות", "מקחו", "מבעשור"]) ∧
    (takenOnTenth true 10 = true ∧ takenOnTenth true 11 = false ∧ takenOnTenth false 11 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaschalLambOfEgyptAndOfGenerations
