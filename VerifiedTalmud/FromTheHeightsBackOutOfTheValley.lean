import VerifiedTalmud.Catalog
/-! 54a:25. The two levels stand for heights and valley. Initially hold repentance absent. Isaiah’s valley image supplies the upward movement. The model records the change of direction without measuring spiritual rank. -/
namespace Talmud.FromTheHeightsBackOutOfTheValley
open Catalog

def words : List String := ["ואם", "מגיס", "לבו", "הקדוש", "ברוך", "הוא", "משפילו", "שנאמר", "ומבמות", "הגיא", "ואם", "חוזר", "בו", "הקב\"ה", "מגביהו", "שנאמר", "(ישעיהו", "מ,", "ד)", "כל", "גיא", "ינשא"]

abbrev level592 (proud returns : Bool) := if proud && !returns then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 16).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 7 = ["ואם", "מגיס", "לבו", "הקדוש", "ברוך", "הוא", "משפילו"]) ∧
    (level592 p false = 0 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «isaiah» = true ∧
     (words.drop 10).take 5 = ["ואם", "חוזר", "בו", "הקב\"ה", "מגביהו"] ∧
     (words.drop 19).take 3 = ["כל", "גיא", "ינשא"]) ∧
    (level592 true r > level592 true false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FromTheHeightsBackOutOfTheValley
