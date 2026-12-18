import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 9a:8. In Rava’s reading the third cup remains future. An empty entry represents a future occasion without a named ruler. -/
namespace Talmud.EgyptThreeCups
open Catalog

def mosesTime : List String := ["ששתת", "בימי", "משה"]
def nechoTime : List String := ["ששתת", "בימי", "פרעה", "נכה"]

def occasions : List (Option Person) := [some «moses», some «pharaoh-necho-ii», none]

def attribution8 : List String := ["איני", "והאמר", "רבא", "שלשה", "כוסות", "האמורות", "במצרים", "למה", "אחת", "ששתת", "בימי", "משה", "ואחת", "ששתת", "בימי", "פרעה", "נכה", "ואחת", "שעתידה", "לשתות", "עם", "חברותיה"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution8.drop 1).take 2 = ["והאמר", "רבא"]) else
  if p = «moses» then decide ((attribution8.drop 11).take 1 = ["משה"]) else
  if p = «pharaoh-necho-ii» then decide ((attribution8.drop 15).take 2 = ["פרעה", "נכה"]) else
  false

theorem namedPair : (participant «rava» = true ∧
     participant «moses» = true ∧
     participant «pharaoh-necho-ii» = true) ∧
    (occasions.filterMap id = [«moses»,«pharaoh-necho-ii»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem future (n : Nat) : (participant «rava» = true ∧
     participant «moses» = true ∧
     participant «pharaoh-necho-ii» = true) ∧
    (occasions[n]? = some none ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  match n with
  | 0 | 1 | 2 => decide
  | n + 3 => simp [occasions]

theorem namedTime : (participant «rava» = true ∧
     participant «moses» = true ∧
     participant «pharaoh-necho-ii» = true) ∧
    (mosesTime.take 2 = nechoTime.take 2 ∧ mosesTime.length + 1 = nechoTime.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EgyptThreeCups
