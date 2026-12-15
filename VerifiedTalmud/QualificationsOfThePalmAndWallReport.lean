import VerifiedTalmud.Catalog
/-! 111a:2–4. Use whole cubits with no alternate path. Model the scope of the reported belief only. Treat this as a separate qualification to the second item in the report. -/
namespace Talmud.QualificationsOfThePalmAndWallReport
open Catalog

def paragraph2 : List String := ["אמר", "ריש", "לקיש", "ארבעה", "דברים", "העושה", "אותן", "דמו", "בראשו", "ומתחייב", "בנפשו", "אלו", "הן", "הנפנה", "בין", "דקל", "לכותל", "והעובר", "בין", "שני", "דקלים", "והשותה", "מים", "שאולין", "והעובר", "על", "מים", "שפוכין", "ואפילו", "שפכתו", "אשתו", "בפניו"]
def paragraph3 : List String := ["הנפנה", "בין", "דקל", "לכותל", "לא", "אמרן", "אלא", "דלית", "ליה", "ארבע", "אמות", "אבל", "אית", "ליה", "ארבע", "אמות", "לית", "לן", "בה", "וכי", "לית", "ליה", "ארבע", "אמות", "לא", "אמרן", "אלא", "דליכא", "דירכא", "אחרינא", "אבל", "איכא", "דירכא", "אחרינא", "לית", "לן", "בה"]
def paragraph4 : List String := ["והעובר", "בין", "שני", "דקלים", "לא", "אמרן", "אלא", "דלא", "פסקינהו", "רשות", "הרבים", "אבל", "פסקינהו", "רשות", "הרבים", "לית", "לן", "בה", "השותה", "מים", "שאולין", "לא", "אמרן", "אלא", "דשיילינהו", "קטן", "אבל", "גדול", "לית", "לן", "בה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev palmWall (gap : Nat) (otherPath : Bool) : Prop := gap < 4 ∧ otherPath = false
abbrev twoPalms (publicWay : Bool) := !publicWay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 5 = ["אמר", "ריש", "לקיש", "ארבעה", "דברים"] ∧
     (words.drop 32).take 11 = ["הנפנה", "בין", "דקל", "לכותל", "לא", "אמרן", "אלא", "דלית", "ליה", "ארבע", "אמות"] ∧
     (words.drop 62).take 7 = ["אבל", "איכא", "דירכא", "אחרינא", "לית", "לן", "בה"]) ∧
    ((palmWall d false ∧ ¬ palmWall (d+1) false) ↔ d = 3) := by
  refine ⟨by decide, ?_⟩
  simp [palmWall]; omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 69).take 11 = ["והעובר", "בין", "שני", "דקלים", "לא", "אמרן", "אלא", "דלא", "פסקינהו", "רשות", "הרבים"] ∧
     (words.drop 80).take 7 = ["אבל", "פסקינהו", "רשות", "הרבים", "לית", "לן", "בה"]) ∧
    (twoPalms p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.QualificationsOfThePalmAndWallReport
