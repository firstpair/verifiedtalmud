import VerifiedTalmud.Catalog
/-! 46a:1–2. Fix dough significant by prohibition on Passover. At other times only an owner particular about its removal makes it count separately from the bowl. For food below one egg, express all volumes in a common unit and assume the dough qualifies for combination. -/
namespace Talmud.TheDoughAndTheEggBulk
open Catalog

def paragraph1 : List String := ["לענין", "צירוף", "טומאה", "בפסח", "ובשאר", "ימות", "השנה", "איכא", "פלוגתא"]
def paragraph2 : List String := ["היכי", "דמי", "כגון", "דאיכא", "פחות", "מכביצה", "אוכלין", "ונגעו", "בהאי", "בצק", "בפסח", "דאיסורו", "חשוב", "מצטרף", "בשאר", "ימות", "השנה", "דבקפידא", "תליא", "מילתא", "אם", "מקפיד", "עליו", "מצטרף", "אם", "רוצה", "בקיומו", "הרי", "הוא", "כעריבה"]

def words : List String := paragraph1 ++ paragraph2
abbrev joins200 (pesach particular : Bool) := pesach || particular
abbrev enough200 (food dough egg : Nat) := egg ≤ food + dough

theorem textualCase (p : Bool) :
    ((words.drop 19).take 4 = ["בפסח", "דאיסורו", "חשוב", "מצטרף"] ∧
     (words.drop 29).take 10 = ["אם", "מקפיד", "עליו", "מצטרף", "אם", "רוצה", "בקיומו", "הרי", "הוא", "כעריבה"]) ∧
    (joins200 true p = true ∧ joins200 false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f d e : Nat) :
    ((words.drop 13).take 3 = ["פחות", "מכביצה", "אוכלין"] ∧
     (words.drop 22).take 4 = ["מצטרף", "בשאר", "ימות", "השנה"]) ∧
    (f < e → (enough200 f d e ↔ e - f ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold enough200
  omega

end Talmud.TheDoughAndTheEggBulk
