import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 26b:4–5. Code 1 is an apostate, 2 a heretic. The first flag marks the view that spite makes a heretic, the second that he eats out of spite; by both views appetite makes him only an apostate, and by the second view even spite does. The baraita calls him an apostate although it seems spiteful; the answer is that he wanted to taste the forbidden thing, so it is appetite. The flag marks the first view; with appetite the result is apostate either way. -/
namespace Talmud.AppetiteOrSpiteApostate
open Catalog

def paragraph4 : List String := ["איתמר", "מומר", "פליגי", "רב", "אחא", "ורבינא", "חד", "אמר", "לתיאבון", "מומר", "להכעיס", "מין", "הוי", "וחד", "אמר", "אפילו", "להכעיס", "נמי", "מומר", "אלא", "איזהו", "מין", "זה", "העובד", "אלילי", "כוכבים"]
def paragraph5 : List String := ["מיתיבי", "אכל", "פרעוש", "אחד", "או", "יתוש", "אחד", "הרי", "זה", "מומר", "והא", "הכא", "דלהכעיס", "הוא", "וקתני", "מומר", "התם", "בעי", "למיטעם", "טעמא", "דאיסורא"]

def words : List String := paragraph4 ++ paragraph5
abbrev classify (firstView spite : Bool) : Nat := if firstView && spite then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 3).take 2 = ["רב", "אחא"]) else
  if p = «ravina-unspecified» then decide ((words.drop 5).take 1 = ["ורבינא"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 6).take 7 = ["חד", "אמר", "לתיאבון", "מומר", "להכעיס", "מין", "הוי"]) ∧
    (classify f false = 1 ∧ classify false s = 1 ∧ classify true true = 2) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-aha» = true ∧
     inPassage «ravina-unspecified» = true ∧
     (words.drop 42).take 5 = ["התם", "בעי", "למיטעם", "טעמא", "דאיסורא"]) ∧
    (classify f false = 1) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AppetiteOrSpiteApostate
