import VerifiedTalmud.Catalog
/-! 98a:8–10. The first flag records a change in the body of the property, the second that the damage is evident. The cow stands as before, so the human court exempts him even though the damage is evident. Even slitting is exempt in human courts; the baraita teaches that even work whose damage is not evident is liable by the laws of Heaven. -/
namespace Talmud.SlitEarOfAnotherCow
open Catalog

def paragraph8 : List String := ["ואמר", "רבה", "הצורם", "אוזן", "פרתו", "של", "חבירו", "פטור", "מאי", "טעמא", "פרה", "כדקיימא", "קיימא", "דלא", "עבד", "ולא", "מידי", "וכולהו.", "שוורים", "לאו", "לגבי", "מזבח", "קיימי"]
def paragraph9 : List String := ["מתיב", "רבא", "העושה", "מלאכה", "במי", "חטאת", "ובפרת", "חטאת", "פטור", "מדיני", "אדם", "וחייב", "בדיני", "שמים", "מלאכה", "הוא", "דלא", "מינכר", "היזיקה", "אבל", "צורם", "דמינכר", "היזיקה", "הכי", "נמי", "דמחייב", "בדיני", "אדם"]
def paragraph10 : List String := ["אמרי", "הוא", "הדין", "דאפילו", "צורם", "פטור", "והא", "קא", "משמע", "לן", "דאפילו", "מלאכה", "דלא", "מינכר", "היזיקה", "חייב", "בדיני", "שמים"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev humanCourtPays (bodyChanged evident : Bool) := bodyChanged
abbrev heavenlyLiable (damage evident : Bool) := damage

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["ואמר", "רבה", "הצורם"]) else
  if p = «rava» then decide ((words.drop 23).take 3 = ["מתיב", "רבא", "העושה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["הצורם", "אוזן", "פרתו", "של", "חבירו", "פטור"]) ∧
    (humanCourtPays false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 61).take 8 = ["דאפילו", "מלאכה", "דלא", "מינכר", "היזיקה", "חייב", "בדיני", "שמים"]) ∧
    (heavenlyLiable true e = true ∧ humanCourtPays false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.SlitEarOfAnotherCow
