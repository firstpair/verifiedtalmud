import VerifiedTalmud.Catalog
/-! 3a:1–2. The flag says whether the offering came from the Israelite. Unresolved. -/
namespace Talmud.SubstitutionUnresolved
open Catalog

def paragraph1 : List String := ["על", "של", "חבירו", "טובת", "הנאה", "שלו"]
def paragraph2 : List String := ["א\"ל", "התם", "הוא", "דקאתי", "מכח", "ישראל", "משום", "הכי", "אזלינן", "בתר", "מתכפר", "והוה", "ליה", "תחילתו", "וסופו", "ביד", "ישראל", "אבל", "הכא", "הכי", "קא", "מיבעיא", "ליה", "מי", "בעינן", "מתחילה", "ועד", "סוף", "דתיקו", "ברשות", "מאן", "דעביד", "תמורה", "תיקו"]

def words : List String := paragraph1 ++ paragraph2
abbrev decided2700 (fromIsraelite : Bool) : Bool := fromIsraelite

theorem textualCase  :
    ((words.drop 0).take 6 = ["על", "של", "חבירו", "טובת", "הנאה", "שלו"]) ∧
    (decided2700 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 1 = ["תיקו"]) ∧
    (decided2700 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SubstitutionUnresolved
