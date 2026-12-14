import VerifiedTalmud.Catalog
/-! 10a:20–21. The first flag marks their wisdom, the second having bread and clothing. Rabbi Elazar Ḥisma and Rabbi Yoḥanan ben Gudgeda were wise and unprovided for. They stayed away at the first summons, taking the appointment for authority, and came at the second. -/
namespace Talmud.TwoStudentsOnDryLand
open Catalog

def paragraph20 : List String := ["אמר", "ליה", "כל", "כך", "בידך", "ואתה", "עולה", "בספינה", "א\"ל", "עד", "שאתה", "תמה", "עלי", "תמה", "על", "שני", "תלמידים", "שיש", "לך", "ביבשה", "רבי", "אלעזר", "חסמא", "ורבי", "יוחנן", "בן", "גודגדא", "שיודעין", "לשער", "כמה", "טפות", "יש", "בים", "ואין", "להם", "פת", "לאכול", "ולא", "בגד", "ללבוש", "נתן", "דעתו", "להושיבם", "בראש"]
def paragraph21 : List String := ["כשעלה", "שלח", "להם", "ולא", "באו", "חזר", "ושלח", "ובאו", "אמר", "להם", "כמדומין", "אתם", "ששררה", "אני", "נותן", "לכם"]

def words : List String := paragraph20 ++ paragraph21
abbrev meritsSeat (wise provided : Bool) := wise && !provided
abbrev came (summons : Nat) (thoughtAuthority : Bool) : Bool := decide (2 ≤ summons) || !thoughtAuthority

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hisma» then decide ((words.drop 20).take 3 = ["רבי", "אלעזר", "חסמא"]) else
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 23).take 4 = ["ורבי", "יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-elazar-hisma» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 27).take 13 = ["שיודעין", "לשער", "כמה", "טפות", "יש", "בים", "ואין", "להם", "פת", "לאכול", "ולא", "בגד", "ללבוש"]) ∧
    (meritsSeat true false = true ∧ meritsSeat false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-hisma» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 45).take 7 = ["שלח", "להם", "ולא", "באו", "חזר", "ושלח", "ובאו"]) ∧
    (came 1 true = false ∧ came 2 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoStudentsOnDryLand
