import VerifiedTalmud.Catalog
/-! 30b:3–4. The first flag is Rabbi Yosei’s view, the second that the son was already a nazirite when his father died. One who vowed afterward on condition shaves with his father’s money; if both were nazirites, it goes to gift offerings. “This is the one” means they reverse Rabbi Yosei: only a son who was already a nazirite may use the money. Plain Rabbi Eliezer of the baraita is taken to be Rabbi Eliezer ben Hyrcanus, and Rabbi Yehuda is Rabbi Yehuda bar Ilai. -/
namespace Talmud.ShavingWithTheFathersNaziriteMoney
open Catalog

def paragraph3 : List String := ["מי", "שהיה", "אביו", "נזיר", "והפריש", "אביו", "מעות", "לנזירותו", "ומת", "ואמר", "הריני", "נזיר", "על", "מנת", "שאגלח", "על", "מעות", "אבא", "זהו", "שמגלח", "על", "מעות", "אביו", "אבל", "מי", "שהיה", "הוא", "ואביו", "נזירים", "והפריש", "אביו", "מעות", "לנזירותו", "ומת", "הרי", "אלו", "יפלו", "לנדבה", "דברי", "ר'", "יוסי"]
def paragraph4 : List String := ["ר'", "אליעזר", "ור'", "מאיר", "ורבי", "יהודה", "אמרו", "זה", "הוא", "שמגלח", "על", "מעות", "אביו"]

def words : List String := paragraph3 ++ paragraph4
abbrev usesFathersMoney (yoseView alreadyNazirite : Bool) : Bool := if yoseView then !alreadyNazirite else alreadyNazirite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 40).take 1 = ["יוסי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 42).take 1 = ["אליעזר"]) else
  if p = «rabbi-meir» then decide ((words.drop 43).take 2 = ["ור'", "מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 45).take 2 = ["ורבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 5 = ["הרי", "אלו", "יפלו", "לנדבה", "דברי"]) ∧
    (usesFathersMoney true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 48).take 6 = ["זה", "הוא", "שמגלח", "על", "מעות", "אביו"]) ∧
    (usesFathersMoney false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShavingWithTheFathersNaziriteMoney
