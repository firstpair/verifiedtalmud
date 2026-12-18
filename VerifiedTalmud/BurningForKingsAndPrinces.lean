import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:11. Yes, and it is not a way of the Amorites, as Jeremiah said: “with the burnings of your fathers the kings”. The flags mark a king and a nasi. Just as one burns for kings, so one burns for the princes (nesi’im); for others the baraita allows nothing. -/
namespace Talmud.BurningForKingsAndPrinces
open Catalog

def words : List String := ["גופא", "שורפין", "על", "המלכים", "ואין", "בו", "משום", "דרכי", "האמורי", "שנאמר", "(ירמיהו", "לד,", "ה)", "בשלום", "תמות", "ובמשרפות", "אבותיך", "המלכים", "וגו'", "וכשם", "ששורפין", "על", "המלכים", "כך", "שורפין", "על", "הנשיאים"]

abbrev mayBurn (king nasi : Bool) : Bool := king || nasi


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 10).take 3 = ["(ירמיהו", "לד,", "ה)"]) else
  if p = «zedekiah» then decide ((words.drop 13).take 2 = ["בשלום", "תמות"]) else
  false

theorem textualCase (n : Bool) :
    (participant «jeremiah» = true ∧
     participant «zedekiah» = true) ∧
    (((words.drop 1).take 8 = ["שורפין", "על", "המלכים", "ואין", "בו", "משום", "דרכי", "האמורי"]) ∧
    (mayBurn true n = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (participant «jeremiah» = true ∧
     participant «zedekiah» = true) ∧
    (((words.drop 23).take 4 = ["כך", "שורפין", "על", "הנשיאים"]) ∧
    (mayBurn false true = true ∧ mayBurn false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurningForKingsAndPrinces
