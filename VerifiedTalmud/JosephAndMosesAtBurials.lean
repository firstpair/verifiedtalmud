import VerifiedTalmud.Catalog
/-! 13a:12–13. The first flag marks royal standing, the second a son of the deceased. All the sons carried Jacob, yet they left the lead to the son who was also a ruler. Code occupation with a commandment as one and with the spoils as two. -/
namespace Talmud.JosephAndMosesAtBurials
open Catalog

def paragraph12 : List String := ["ואי", "לא", "עסק", "ביה", "יוסף", "אחיו", "לא", "הוו", "מעסקי", "ביה", "והכתיב", "(בראשית", "נ,", "יג)", "וישאו", "אותו", "בניו", "ארצה", "כנען", "אמרו", "הניחו", "לו", "כבודו", "במלכים", "יותר", "מבהדיוטות"]
def paragraph13 : List String := ["מי", "לנו", "גדול", "מיוסף", "כו'", "ת\"ר", "בא", "וראה", "כמה", "חביבות", "מצות", "על", "משה", "רבינו", "שכל", "ישראל", "כולן", "נתעסקו", "בביזה", "והוא", "נתעסק", "במצות", "שנאמר", "(משלי", "י,", "ח)", "חכם", "לב", "יקח", "מצות", "וגו'"]

def words : List String := paragraph12 ++ paragraph13
abbrev leadsBurial (king son : Bool) := king && son
abbrev occupation (p : Person) : Nat := if p = «moses» then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 2).take 3 = ["עסק", "ביה", "יוסף"]) else
  if p = «moses» then decide ((words.drop 38).take 2 = ["משה", "רבינו"]) else
  false

theorem textualCase (k s : Bool) :
    (inPassage «joseph» = true ∧
     inPassage «moses» = true ∧
     (words.drop 19).take 7 = ["אמרו", "הניחו", "לו", "כבודו", "במלכים", "יותר", "מבהדיוטות"]) ∧
    (leadsBurial k s = true ↔ (k = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

theorem consequence  :
    (inPassage «joseph» = true ∧
     inPassage «moses» = true ∧
     (words.drop 40).take 8 = ["שכל", "ישראל", "כולן", "נתעסקו", "בביזה", "והוא", "נתעסק", "במצות"]) ∧
    (occupation «moses» = 1 ∧ occupation «moses» < 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JosephAndMosesAtBurials
