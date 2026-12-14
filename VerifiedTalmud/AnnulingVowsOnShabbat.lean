import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 157a:9–10. The first flag marks an annulment for the needs of Shabbat, the second the view that annulment is allowed all day. Annulment for Shabbat is allowed in any case. Since the baraita allows only what Shabbat needs, the annulment period is twenty-four hours, not the whole day. -/
namespace Talmud.AnnulingVowsOnShabbat
open Catalog

def paragraph9 : List String := ["לישנא", "אחרינא", "איבעיא", "להו", "לצורך", "אתרוייהו", "קתני", "ושלא", "לצורך", "לא", "אלמא", "הפרת", "נדרים", "מעת", "לעת", "או", "דילמא", "כי", "קתני", "לצורך", "אשאלה", "הוא", "דקתני", "אבל", "הפרת", "נדרים", "אפילו", "שלא", "לצורך", "אלמא", "הפרת", "נדרים", "כל", "היום"]
def paragraph10 : List String := ["תא", "שמע", "דתני", "רב", "זוטי", "דבי", "רב", "פפי", "מפירין", "נדרים", "בשבת", "לצורך", "השבת", "לצורך", "השבת", "אין", "שלא", "לצורך", "השבת", "לא", "אלמא", "הפרת", "נדרים", "מעת", "לעת"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayAnnulOnShabbat (forShabbat fullDayRule : Bool) := forShabbat || fullDayRule

def inPassage (p : Person) : Bool :=
  if p = «zutei-of-the-school-of-rav-pappi» then decide ((words.drop 37).take 5 = ["רב", "זוטי", "דבי", "רב", "פפי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «zutei-of-the-school-of-rav-pappi» = true ∧
     (words.drop 42).take 5 = ["מפירין", "נדרים", "בשבת", "לצורך", "השבת"]) ∧
    (mayAnnulOnShabbat true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «zutei-of-the-school-of-rav-pappi» = true ∧
     (words.drop 23).take 6 = ["אבל", "הפרת", "נדרים", "אפילו", "שלא", "לצורך"]) ∧
    (mayAnnulOnShabbat s r = false ↔ (s = false ∧ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.AnnulingVowsOnShabbat
