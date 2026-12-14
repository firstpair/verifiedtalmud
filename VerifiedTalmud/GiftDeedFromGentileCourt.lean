import VerifiedTalmud.Catalog
/-! 10b:11–12. The first flag marks payment made before the court; the deed is then only evidence. A gift has no payment, so it is acquired only if the deed has force; the rule that the law of the kingdom is law gives it that force. -/
namespace Talmud.GiftDeedFromGentileCourt
open Catalog

def paragraph11 : List String := ["בשלמא", "מכר", "מכי", "יהיב", "זוזי", "קמייהו", "הוא", "דקנה", "ושטרא", "ראיה", "בעלמא", "הוא", "דאי", "לא", "יהיב", "זוזי", "קמייהו", "לא", "הוו", "מרעי", "נפשייהו", "וכתבין", "ליה", "שטרא"]
def paragraph12 : List String := ["אלא", "מתנה", "במאי", "קא", "קני", "לאו", "בהאי", "שטרא", "והאי", "שטרא", "חספא", "בעלמא", "הוא", "אמר", "שמואל", "דינא", "דמלכותא", "דינא"]

def words : List String := paragraph11 ++ paragraph12
abbrev acquired (paidBeforeCourt deedHasForce : Bool) := paidBeforeCourt || deedHasForce

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 10 = ["מכי", "יהיב", "זוזי", "קמייהו", "הוא", "דקנה", "ושטרא", "ראיה", "בעלמא", "הוא"]) ∧
    (acquired true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 39).take 3 = ["דינא", "דמלכותא", "דינא"]) ∧
    (acquired false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GiftDeedFromGentileCourt
