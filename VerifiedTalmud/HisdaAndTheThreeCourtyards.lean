import VerifiedTalmud.Catalog
/-! 91a:9–11. Two permitted transfers can have forbidden endpoints only if the intermediate courtyard is the central one and the two endpoints are distinct outer courtyards. With both objects in the center, no verdict depending on the present yard alone can reproduce permission from each outer origin to the left yard. -/
namespace Talmud.HisdaAndTheThreeCourtyards
open Catalog

def paragraph9 : List String := ["מתקיף", "לה", "רב", "חסדא", "לשמואל", "ולרבי", "יוחנן", "יאמרו", "שני", "כלים", "בחצר", "אחת", "זה", "מותר", "וזה", "אסור"]
def paragraph10 : List String := ["ר\"ש", "לטעמיה", "דלא", "גזר", "דתנן", "א\"ר", "שמעון", "למה", "הדבר", "דומה", "לשלש", "חצירות", "הפתוחות", "זו", "לזו", "ופתוחות", "לרה\"ר", "ועירבו", "שתי", "החיצונות", "עם", "האמצעית", "היא", "מותרת", "עמהן", "והן", "מותרות", "עמה", "וב'", "החיצונות", "אסורין", "זו", "עם", "זו"]
def paragraph11 : List String := ["ולא", "גזר", "דילמא", "אתי", "לאפוקי", "מאני", "דהא", "חצר", "להא", "חצר", "ה\"נ", "לא", "גזרינן", "דילמא", "אתי", "לאפוקי", "מאני", "דבתים", "לחצר"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Yard where
 | left | center | right
 deriving DecidableEq
def share (a b : Yard) := a == b || a == .center || b == .center

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 2 = ["רב", "חסדא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["לשמואל"]) else
  false

theorem textualCase (a b c : Yard) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 34).take 4 = ["שתי", "החיצונות", "עם", "האמצעית"] ∧
     (words.drop 38).take 6 = ["היא", "מותרת", "עמהן", "והן", "מותרות", "עמה"] ∧
     (words.drop 45).take 5 = ["החיצונות", "אסורין", "זו", "עם", "זו"]) ∧
    ((share a b = true ∧ share b c = true ∧ share a c = false) ↔ b = .center ∧ a ≠ .center ∧ c ≠ .center ∧ a ≠ c) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 8 = ["שני", "כלים", "בחצר", "אחת", "זה", "מותר", "וזה", "אסור"] ∧
     (words.drop 45).take 5 = ["החיצונות", "אסורין", "זו", "עם", "זו"]) ∧
    (¬ ∃ f : Yard → Bool, ∀ x, share x .center = true → f .center = share x .left) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h .left rfl).symm.trans (h .right rfl); contradiction

end Talmud.HisdaAndTheThreeCourtyards
