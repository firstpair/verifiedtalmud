import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 27a:4, 27a:9, 27a:15. For Shmuel’s comparison treat the prior maamar as weakening the efficacy of ḥalitza for the other woman. Only the effect on the other woman is tested, leaving any required divorce document separate. Use the sisters’ names as hypothetical labels. Starting with Leah herself creates a relative’s co-wife obstacle. Starting with her co-wife avoids that weakening in the reply. Both are weaker than the ordinary case for the preceding test. Two priority proposals remain possible, favoring a start toward release or proximity to marriage. This test by itself does not distinguish them. -/
namespace Talmud.ReleaseOrderForSistersAndCoWives
open Catalog

def paragraph4 : List String := ["חלץ", "לבעלת", "המאמר", "לא", "נפטרה", "צרה", "לצרה", "נפטרה", "בעלת", "מאמר"]
def paragraph9 : List String := ["אי", "הכי", "חלץ", "לצרות", "נפטרו", "אחיות", "ואצרת", "רחל", "מי", "מיפטרא", "והא", "תנן", "אסור", "אדם", "בצרת", "קרובת", "חלוצתו"]
def paragraph15 : List String := ["איבעיא", "להו"]
def context27ap3 : List String := ["גופא", "אמר", "שמואל", "חלץ", "לאחיות", "לא", "נפטרו", "צרות", "לצרות", "נפטרו", "אחיות", "חלץ", "לבעלת", "הגט", "לא", "נפטרה", "צרה", "לצרה", "נפטרה", "בעלת", "הגט"]
def context27ap7 : List String := ["אי", "הכי", "חלץ", "לאחיות", "אמאי", "לא", "נפטרו", "צרות", "בשלמא", "צרה", "דרחל", "לא", "תיפטר", "דכיון", "דחלץ", "לה", "ללאה", "והדר", "חלץ", "לרחל", "הויא", "לה", "חליצה", "דרחל", "חליצה", "פסולה", "אלא", "צרה", "דלאה", "תיפטר"]
def context27ap10 : List String := ["שמואל", "נמי", "התחיל", "ולא", "התחיל", "קאמר", "התחיל", "באחיות", "לא", "יגמור", "בצרות", "דתנן", "אסור", "אדם", "בצרת", "קרובת", "חלוצתו", "התחיל", "בצרות", "יגמור", "אף", "באחיות", "דתנן", "מותר", "אדם", "בקרובת", "צרת", "חלוצתו"]
def context27bp1 : List String := ["בעלת", "הגט", "ובעלת", "מאמר", "איזו", "מהן", "קודמת", "בעלת", "הגט", "עדיפא", "משום", "דאתחיל", "בה", "בחליצה", "או", "דלמא", "בעלת", "מאמר", "עדיפא", "משום", "דקרובה", "לביאה"]
def words : List String := paragraph4 ++ paragraph9 ++ paragraph15

def effective (selectedWeaker otherWeaker : Bool) :=
  !selectedWeaker || otherWeaker

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context27ap3.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «leah-example-yevamot» then decide ((context27ap7.drop 16).take 1 = ["ללאה"]) else
  if p = «rachel-example-yevamot» then decide ((words.drop 17).take 1 = ["רחל"]) else
  false

theorem differentDirections (s o : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 6 = ["חלץ", "לבעלת", "המאמר", "לא", "נפטרה", "צרה"]) ∧
    (effective s o = false ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem rachelAndLeah (beganWithSister : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «leah-example-yevamot» = true ∧
     inPassage «rachel-example-yevamot» = true ∧
     (context27ap10.drop 6).take 5 = ["התחיל", "באחיות", "לא", "יגמור", "בצרות"] ∧
     (words.drop 16).take 4 = ["ואצרת", "רחל", "מי", "מיפטרא"]) ∧
    (effective beganWithSister false = true ↔ beganWithSister = false) := by
  refine ⟨by decide, ?_⟩
  cases beganWithSister <;> decide

theorem whichTakesPriority (favorRelease : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (context27bp1.drop 0).take 7 = ["בעלת", "הגט", "ובעלת", "מאמר", "איזו", "מהן", "קודמת"] ∧
     (words.drop 27).take 2 = ["איבעיא", "להו"]) ∧
    (effective true false = false ∧ effective true true = true ∧ (favorRelease, !favorRelease) ≠ (!favorRelease, favorRelease)) := by
  refine ⟨by decide, ?_⟩
  cases favorRelease <;> decide

end Talmud.ReleaseOrderForSistersAndCoWives
