import VerifiedTalmud.Catalog
/-! 95a:4. His question ranges over every conquered city. Sizes represent his perceptions in the narrative. Comparing Jerusalem only with the largest city would be weaker. Even granting the reported perception, no premise identifies the perceived sizes with actual ones. A second ranking can reverse the first. -/
namespace Talmud.JerusalemInSennacheribsEyes
open Catalog

def words : List String := ["כי", "מטו", "לירושלם", "שדי", "ליה", "ביסתרקי", "עד", "דסליק", "ויתיב", "מעילוי", "שורה", "עד", "דחזיוה", "לכולה", "ירושלם", "כי", "חזייה", "איזוטר", "בעיניה", "אמר", "הלא", "דא", "היא", "קרתא", "דירושלם", "דעלה", "ארגישית", "כל", "משיריתי", "ועלה", "כבשית", "כל", "מדינתא", "הלא", "היא", "זעירא", "וחלשא", "מכל", "כרכי", "עממיא", "דכבשית", "בתקוף", "ידי", "עלה", "וקם", "ומניד", "ברישיה", "מוביל", "ומייתי", "בידיה", "על", "טור", "בית", "מקדשא", "דבציון", "ועל", "עזרתא", "דבירושלם"]

abbrev smaller824 (jerusalem : Nat) (cities : List Nat) := ∀ c ∈ cities, jerusalem < c

def inPassage (p : Person) : Bool :=
  if p = «sennacherib» then decide ((words.drop 15).take 4 = ["כי", "חזייה", "איזוטר", "בעיניה"]) else
  false

theorem textualCase (j x : Nat) (xs : List Nat) :
    (inPassage «sennacherib» = true ∧
     (words.drop 15).take 4 = ["כי", "חזייה", "איזוטר", "בעיניה"] ∧
     (words.drop 33).take 10 = ["הלא", "היא", "זעירא", "וחלשא", "מכל", "כרכי", "עממיא", "דכבשית", "בתקוף", "ידי"]) ∧
    (smaller824 j (x :: xs) ↔ j < x ∧ smaller824 j xs) := by
  refine ⟨by decide, ?_⟩
  simp [smaller824]

theorem consequence  :
    (inPassage «sennacherib» = true ∧
     (words.drop 44).take 3 = ["וקם", "ומניד", "ברישיה"]) ∧
    (∃ seen actual : Nat, smaller824 seen [2,3] ∧ ¬ smaller824 actual [2,3]) := by
  refine ⟨by decide, ?_⟩
  exact ⟨1, 3, by simp [smaller824]⟩

end Talmud.JerusalemInSennacheribsEyes
