import VerifiedTalmud.Catalog
/-! 2a:8–9. The flags mark that the court ruled and that her act was the one it permitted. She is liable for an offering when the act is not covered. The third flag marks the stricter view, stated before this span, that the court must say “you are permitted to do.” The mishnayot cited by Rabbi Abba and by Ravina, who is not linked, lack those words. -/
namespace Talmud.CourtRulingWithoutToDo
open Catalog

def paragraph8 : List String := ["אמר", "רבי", "אבא", "והא", "לא", "תנן", "הכי", "הורו", "לה", "ב\"ד", "להנשא", "והלכה", "וקלקלה", "חייבת", "בקרבן", "שלא", "התירו", "לה", "אלא", "להנשא"]
def paragraph9 : List String := ["אמר", "רבינא", "והא", "לא", "תנן", "הכי", "הורו", "ב\"ד", "לעבור", "על", "אחת", "מכל", "מצות", "האמורות", "בתורה", "תו", "לא", "מידי:"]

def words : List String := paragraph8 ++ paragraph9
abbrev covered (courtRuled actWithinRuling : Bool) := courtRuled && actWithinRuling
abbrev complete (saidPermitted saidToDo strictView : Bool) := saidPermitted && (saidToDo || !strictView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 15).take 5 = ["שלא", "התירו", "לה", "אלא", "להנשא"]) ∧
    (covered r a = true ↔ (r = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-abba» = true ∧
     (words.drop 28).take 7 = ["לעבור", "על", "אחת", "מכל", "מצות", "האמורות", "בתורה"]) ∧
    (complete true false v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CourtRulingWithoutToDo
