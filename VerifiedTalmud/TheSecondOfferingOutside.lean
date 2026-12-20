import VerifiedTalmud.Catalog
/-! 80b:1. Apply Rabbi Oshaya’s argument with Rabbi Shimon’s requirement of an effective act. Hold every other condition fixed. Only an unusable first act distinguishes the two approaches to counting the first slaughter. For the two consecrated animals outside, a second offering otherwise fit for the sanctuary would also incur the outside penalty on the proposed analysis. That gives the objection to reading only the first as liable. -/
namespace Talmud.TheSecondOfferingOutside
open Catalog

def words : List String := ["קמא", "מיקטל", "קטליה", "שני", "מתקבל", "בפנים", "הוא", "כרת", "נמי", "ליחייב"]
def context80ap21 : List String := ["כיצד", "השוחט", "וכו':", "אמר", "רבי", "אושעיא", "כולה", "מתניתין", "דלא", "כר'", "שמעון", "ממאי", "מדקא", "תני", "קדשים", "בחוץ", "הראשון", "חייב", "כרת", "ושניהם", "פסולים", "ושניהם", "סופגים", "את", "הארבעים", "מכדי", "שמעינן", "ליה", "לרבי", "שמעון", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]


def secondEligible (firstUsable requireUsable : Bool) := requireUsable && !firstUsable
def outsideLiability (otherwiseEligible firstUsable requireUsable : Bool) :=
  otherwiseEligible && secondEligible firstUsable requireUsable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((context80ap21.drop 5).take 1 = ["אושעיא"]) else
  if p = «shimon-bar-yochai» then decide ((context80ap21.drop 10).take 1 = ["שמעון"]) else
  false

theorem priorAct (usable : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (context80ap21.drop 31).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"] ∧
     (words.drop 0).take 3 = ["קמא", "מיקטל", "קטליה"]) ∧
    (secondEligible usable true ≠ secondEligible usable false ↔ usable = false) := by
  refine ⟨by decide, ?_⟩
  cases usable <;> decide

theorem objection (eligible : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context80ap21.drop 16).take 3 = ["הראשון", "חייב", "כרת"] ∧
     (words.drop 3).take 7 = ["שני", "מתקבל", "בפנים", "הוא", "כרת", "נמי", "ליחייב"]) ∧
    (outsideLiability eligible false true ≠ outsideLiability eligible false false ↔ eligible = true) := by
  refine ⟨by decide, ?_⟩
  cases eligible <;> decide

end Talmud.TheSecondOfferingOutside
