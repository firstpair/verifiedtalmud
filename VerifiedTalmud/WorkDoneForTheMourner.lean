import VerifiedTalmud.Catalog
/-! 11b:5. Count the olives, the jar, the flax, the wool and the watering of his field as one each. The first flag marks work that would be lost if delayed. The teaching, cited in support of Rav Sheisha son of Rav Idi, lets others do it whether or not he is in mourning. -/
namespace Talmud.WorkDoneForTheMourner
open Catalog

def words : List String := ["תניא", "כוותיה", "דרב", "שישא", "בריה", "דרב", "אידי", "אלו", "דברים", "העושין", "לאבל", "בימי", "אבלו", "זיתיו", "הפוכין", "טוענין", "לו", "וכדו", "לגוף", "ופשתנו", "להעלות", "מן", "המשרה", "וצמרו", "להעלות", "מן", "היורה", "ומרביצים", "שדהו", "משתגיע", "עונת", "המים", "שלו"]

abbrev doneByOthers (lossIfDelayed inMourning : Bool) := lossIfDelayed

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 3).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (o j f w i : Nat) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 13).take 4 = ["זיתיו", "הפוכין", "טוענין", "לו"]) ∧
    (o = 1 → j = 1 → f = 1 → w = 1 → i = 1 → o + j + f + w + i = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l m : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 27).take 6 = ["ומרביצים", "שדהו", "משתגיע", "עונת", "המים", "שלו"]) ∧
    (doneByOthers l true = doneByOthers l false ∧ doneByOthers true m = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> decide

end Talmud.WorkDoneForTheMourner
