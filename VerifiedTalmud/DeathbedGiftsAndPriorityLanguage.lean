import VerifiedTalmud.Catalog
/-! 138a:8–11. Keep the listed 200, 300 and 400 amounts to illustrate both forms. Without priority all share exposure. With express ordering exhaust the last amounts first. Assume full availability and measure exposure rather than the share collected. For either the firstborn share or the marriage contract, compare a gift as befits the recipient with a gift in settlement. Assume the recipient elects the larger amount when offered a choice. -/
namespace Talmud.DeathbedGiftsAndPriorityLanguage
open Catalog

def paragraph8 : List String := ["תנו", "רבנן", "שכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלוני", "ושלש", "מאות", "לפלוני", "וארבע", "מאות", "לפלוני", "אין", "אומרין", "כל", "הקודם", "בשטר", "זוכה", "לפיכך", "יצא", "עליו", "שטר", "חוב", "גובה", "מכולם"]
def paragraph9 : List String := ["אבל", "אמר", "תנו", "מאתים", "זוז", "לפלוני", "ואחריו", "לפלוני", "ואחריו", "לפלוני", "אומרין", "כל", "הקודם", "בשטר", "זוכה", "לפיכך", "יצא", "עליו", "שט\"ח", "גובה", "מן", "האחרון", "אין", "לו", "גובה", "משלפניו", "אין", "לו", "גובה", "משלפני", "פניו"]
def paragraph10 : List String := ["תנו", "רבנן", "שכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלוני", "בני", "בכור", "כראוי", "לו", "נוטלן", "ונוטל", "את", "בכורתו", "אם", "אמר", "בבכורתו", "ידו", "על", "העליונה", "רצה", "נוטלן", "רצה", "נוטל", "בכורתו"]
def paragraph11 : List String := ["ושכיב", "מרע", "שאמר", "תנו", "מאתים", "זוז", "לפלונית", "אשתי", "כראוי", "לה", "נוטלתן", "ונוטלת", "את", "כתובתה", "אם", "אמר", "בכתובתה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def context138bp1 : List String := ["ידה", "על", "העליונה", "רצה", "נוטלתן", "רצה", "נוטלת", "כתובתה"]
def exposed (ordered : Bool) (debt laterCapacity : Nat) :=
  0 < debt ∧ (ordered = false ∨ laterCapacity < debt)
def award (additional : Bool) (entitlement : Nat) :=
  if additional then 200 + entitlement else max 200 entitlement

theorem textualCase (d : Nat) :
    ((words.drop 6).take 9 = ["מאתים", "זוז", "לפלוני", "ושלש", "מאות", "לפלוני", "וארבע", "מאות", "לפלוני"] ∧
     (words.drop 22).take 6 = ["יצא", "עליו", "שטר", "חוב", "גובה", "מכולם"] ∧
     (words.drop 34).take 4 = ["ואחריו", "לפלוני", "ואחריו", "לפלוני"] ∧
     (words.drop 47).take 7 = ["גובה", "מן", "האחרון", "אין", "לו", "גובה", "משלפניו"]) ∧
    ((exposed false d 700 ↔ 0 < d) ∧ (exposed true d 400 ↔ 401 ≤ d) ∧ (exposed true d (300 + 400) ↔ 701 ≤ d)) := by
  refine ⟨by decide, ?_⟩
  simp [exposed] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 68).take 8 = ["בני", "בכור", "כראוי", "לו", "נוטלן", "ונוטל", "את", "בכורתו"] ∧
     (words.drop 78).take 4 = ["בבכורתו", "ידו", "על", "העליונה"] ∧
     (words.drop 94).take 7 = ["אשתי", "כראוי", "לה", "נוטלתן", "ונוטלת", "את", "כתובתה"] ∧
     (words.drop 101).take 3 = ["אם", "אמר", "בכתובתה"]) ∧
    (((context138bp1.drop 0).take 8 = ["ידה", "על", "העליונה", "רצה", "נוטלתן", "רצה", "נוטלת", "כתובתה"]) ∧ (award true n = award false n + min 200 n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [award]
  omega

end Talmud.DeathbedGiftsAndPriorityLanguage
