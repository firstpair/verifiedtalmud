import VerifiedTalmud.Catalog
/-! 94a:18–21. The Sages argue from the agreed exemption for the courtyard to the sides. A true flag marks ground the public treads on. -/
namespace Talmud.TroddenSidesOfThoroughfare
open Catalog

def paragraph18 : List String := ["איידי", "דאמור", "רבנן", "מתוכה", "אמר", "איהו", "נמי", "מתוכה"]
def paragraph19 : List String := ["ורבנן", "אמר", "רבי", "אליעזר", "צידי", "רשות", "הרבים", "ומהדרו", "ליה", "אינהו", "מתוכה"]
def paragraph20 : List String := ["הכי", "קאמרי", "ליה", "רבנן", "לרבי", "אליעזר", "מי", "לא", "קא", "מודית", "לן", "היכא", "דטילטל", "מתוכה", "לרשות", "הרבים", "ומרשות", "הרבים", "לתוכה", "דפטור", "מפני", "שהיא", "כרמלית", "צידי", "נמי", "לא", "שנא"]
def paragraph21 : List String := ["ורבי", "אליעזר", "התם", "לא", "קא", "דרסי", "לה", "רבים", "הכא", "קא", "דרסי", "לה", "רבים:"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev sagesExempt (_sides : Bool) := true
abbrev eliezerLiable (trodden : Bool) := trodden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 3 = ["רבי", "אליעזר", "צידי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 38).take 4 = ["דפטור", "מפני", "שהיא", "כרמלית"]) ∧
    (sagesExempt s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 48).take 11 = ["התם", "לא", "קא", "דרסי", "לה", "רבים", "הכא", "קא", "דרסי", "לה", "רבים:"]) ∧
    (eliezerLiable a ≠ eliezerLiable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TroddenSidesOfThoroughfare
