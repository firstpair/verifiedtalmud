import VerifiedTalmud.Catalog
/-! 9b:1–2. The flags: public domain, important person, woman. A dilemma. -/
namespace Talmud.RidingAcquires
open Catalog

def paragraph1 : List String := ["ואי", "רשות", "הרבים", "הוא", "קני", "ואי", "אדם", "חשוב", "הוא", "קני", "ואי", "אשה", "היא", "קניא", "ואי", "איניש", "זילא", "הוא", "קני"]
def paragraph2 : List String := ["בעי", "ר'", "אלעזר", "האומר", "לחבירו", "משוך", "בהמה", "זו", "לקנות", "כלים", "שעליה", "מהו"]

def words : List String := paragraph1 ++ paragraph2
abbrev acquires3278 (street important woman : Bool) : Bool := street || important || woman

theorem textualCase  :
    ((words.drop 0).take 10 = ["ואי", "רשות", "הרבים", "הוא", "קני", "ואי", "אדם", "חשוב", "הוא", "קני"]) ∧
    (acquires3278 false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 9 = ["האומר", "לחבירו", "משוך", "בהמה", "זו", "לקנות", "כלים", "שעליה", "מהו"]) ∧
    (acquires3278 false false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RidingAcquires
