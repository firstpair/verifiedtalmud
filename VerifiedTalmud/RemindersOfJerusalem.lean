import VerifiedTalmud.Catalog
/-! 60b:15–17. Let t be the whole and d the small part omitted, in any common measure. Count the meal, the adornments and the ashes on a bridegroom’s head. -/
namespace Talmud.RemindersOfJerusalem
open Catalog

def paragraph15 : List String := ["עושה", "אדם", "כל", "צרכי", "סעודה", "ומשייר", "דבר", "מועט", "מאי", "היא", "אמר", "רב", "פפא", "כסא", "דהרסנא"]
def paragraph16 : List String := ["עושה", "אשה", "כל", "תכשיטיה", "ומשיירת", "דבר", "מועט", "מאי", "היא", "אמר", "רב", "בת", "צדעא", "שנאמר", "(תהלים", "קלז,", "ה)", "אם", "אשכחך", "ירושלים", "תשכח", "ימיני", "תדבק", "לשוני", "לחכי", "וגו'"]
def paragraph17 : List String := ["מאי", "על", "ראש", "שמחתי", "אמר", "רב", "יצחק", "זה", "אפר", "מקלה", "שבראש", "חתנים", "א\"ל", "רב", "פפא", "לאביי", "היכא", "מנח", "לה", "במקום", "תפילין", "שנאמר", "(ישעיהו", "סא,", "ג)", "לשום", "לאבלי", "ציון", "לתת", "להם", "פאר", "תחת", "אפר"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav» then decide ((words.drop 24).take 3 = ["אמר", "רב", "בת"]) else
  if p = «abaye» then decide ((words.drop 56).take 1 = ["לאביי"]) else
  false

theorem textualCase (t d : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 5).take 3 = ["ומשייר", "דבר", "מועט"] ∧
     (words.drop 19).take 3 = ["ומשיירת", "דבר", "מועט"]) ∧
    (0 < d → d ≤ t → t - d < t) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (m j g : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 48).take 5 = ["זה", "אפר", "מקלה", "שבראש", "חתנים"]) ∧
    (m = 1 → j = 1 → g = 1 → m + j + g = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RemindersOfJerusalem
