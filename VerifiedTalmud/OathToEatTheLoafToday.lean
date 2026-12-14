import VerifiedTalmud.Catalog
/-! 63b:5–6. The first flag chooses Rabbi Yoḥanan’s reason, the second marks a prohibition violated without an action, the third an uncertain warning. For Rabbi Yoḥanan the lack of an action suffices, whatever the warning. For him an uncertain warning is no warning, but a prohibition without an action is punished by flogging. -/
namespace Talmud.OathToEatTheLoafToday
open Catalog

def paragraph5 : List String := ["דאיתמר", "שבועה", "שאוכל", "ככר", "זו", "היום", "ועבר", "היום", "ולא", "אכלה", "ר'", "יוחנן", "ור\"ש", "בן", "לקיש", "דאמרי", "תרוייהו", "אינו", "לוקה", "רבי", "יוחנן", "אמר", "אינו", "לוקה", "משום", "דהוה", "ליה", "לאו", "שאין", "בו", "מעשה", "וכל", "לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו", "אבל", "התראת", "ספק", "שמה", "התראה"]
def paragraph6 : List String := ["ור\"ש", "בן", "לקיש", "אמר", "אינו", "לוקה", "משום", "דהוה", "ליה", "התראת", "ספק", "והתראת", "ספק", "לא", "שמה", "התראה", "אבל", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]

def words : List String := paragraph5 ++ paragraph6
abbrev flogged (byYochanan noAction uncertainWarning : Bool) := if byYochanan then !noAction else !uncertainWarning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 5 = ["רבי", "יוחנן", "אמר", "אינו", "לוקה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 45).take 4 = ["בן", "לקיש", "אמר", "אינו"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 32).take 7 = ["לאו", "שאין", "בו", "מעשה", "אין", "לוקין", "עליו"]) ∧
    (flogged true true w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 56).take 4 = ["ספק", "לא", "שמה", "התראה"]) ∧
    (flogged false true true = false ∧ flogged false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathToEatTheLoafToday
