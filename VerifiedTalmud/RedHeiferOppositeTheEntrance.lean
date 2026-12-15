import VerifiedTalmud.Catalog
/-! 113a:5–6. It is disqualified, and Rabbi Yoḥanan agrees. The first flag is slaughter opposite the entrance; the second that Rabbi Yoḥanan’s view is followed. Rav Adda bar Ahava has two indistinguishable catalog entries and is left unnamed. Slaughter and sprinkling are juxtaposed, so slaughter too must face the entrance; Reish Lakish rules such a heifer fit. The first flag is slaughter opposite the entrance; the second that Rabbi Yoḥanan’s view is followed. -/
namespace Talmud.RedHeiferOppositeTheEntrance
open Catalog

def paragraph5 : List String := ["ולוקמה", "כגון", "ששחטה", "חוץ", "לחומה", "שלא", "כנגד", "הפתח", "דאמר", "רב", "אדא", "בר", "אהבה", "שחטה", "שלא", "כנגד", "הפתח", "פסולה", "שנאמר", "(במדבר", "יט,", "ג)", "ושחט", "והזה"]
def paragraph6 : List String := ["מה", "הזאתה", "כנגד", "הפתח", "אף", "שחיטתה", "כנגד", "הפתח", "וכי", "תימא", "דלא", "מקיש", "והא", "אתמר", "(שחטה", "שלא", "כנגד", "הפתח", "רבי", "יוחנן", "אמר", "פסולה", "ושחט", "והזה", "ר\"ל", "אמר", "כשרה", "(במדבר", "יט,", "ג)", "אל", "מחוץ", "למחנה", "ושחט"]

def words : List String := paragraph5 ++ paragraph6
abbrev validHeifer (opposite yochananView : Bool) : Bool := opposite || !yochananView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 48).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 5 = ["שחטה", "שלא", "כנגד", "הפתח", "פסולה"]) ∧
    (validHeifer false true = false ∧ validHeifer true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 24).take 8 = ["מה", "הזאתה", "כנגד", "הפתח", "אף", "שחיטתה", "כנגד", "הפתח"]) ∧
    (validHeifer false false = true ∧ validHeifer true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.RedHeiferOppositeTheEntrance
