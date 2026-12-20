import VerifiedTalmud.Catalog
/-! 29b:11. Use the ordinary allocation of one reader for the new moon as baseline. Shmuel’s Ki Tissa supplies a different passage, so distinguishability is independent of how many read the portion. Holding a seven-reader Sabbath total fixed, the subsequent alternatives move from six plus one to zero plus seven or three plus four. Both differ from the ordinary assignment without requiring a different text. -/
namespace Talmud.WhatChangesOnShekalim
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "כי", "תשא", "היינו", "דשני", "האי", "ראש", "חדש", "משאר", "ראשי", "חדשים"]
def context29bp7 : List String := ["מאי", "פרשת", "שקלים", "רב", "אמר", "(במדבר", "כח,", "ב)", "צו", "את", "בני", "ישראל", "ואמרת", "אליהם", "את", "קרבני", "לחמי", "ושמואל", "אמר", "(שמות", "ל,", "יב)", "כי", "תשא"]
def context29bp12 : List String := ["אלא", "למ\"ד", "צו", "את", "קרבני", "מאי", "שני", "שני", "דאילו", "ראשי", "חדשים", "קרו", "שיתא", "בעניינא", "דיומא", "וחד", "בדראש", "חודש", "ואילו", "האידנא", "כולהו", "בדראש", "חודש"]
def context29bp15 : List String := ["שני", "דאילו", "ראשי", "חדשים", "קרו", "שיתא", "בעניינא", "דיומא", "וחד", "קרי", "בדראש", "חודש", "ואילו", "האידנא", "קרו", "תלתא", "בעניינא", "דיומא", "וארבעה", "קרו", "בדראש", "חודש"]


def distinguish (newText : Bool) (readers : Nat) :=
  newText = true ∨ readers ≠ 1

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context29bp7.drop 3).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((context29bp7.drop 17).take 2 = ["ושמואל", "אמר"]) else
  false

theorem differentText (n : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (context29bp12.drop 12).take 6 = ["שיתא", "בעניינא", "דיומא", "וחד", "בדראש", "חודש"] ∧
     (words.drop 0).take 5 = ["בשלמא", "למאן", "דאמר", "כי", "תשא"] ∧
     (words.drop 6).take 7 = ["דשני", "האי", "ראש", "חדש", "משאר", "ראשי", "חדשים"]) ∧
    (distinguish true n ∧ (¬ distinguish false n ↔ n = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [distinguish]

theorem differentShare :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context29bp12.drop 12).take 6 = ["שיתא", "בעניינא", "דיומא", "וחד", "בדראש", "חודש"] ∧
     (context29bp12.drop 18).take 5 = ["ואילו", "האידנא", "כולהו", "בדראש", "חודש"] ∧
     (context29bp15.drop 14).take 8 = ["קרו", "תלתא", "בעניינא", "דיומא", "וארבעה", "קרו", "בדראש", "חודש"] ∧
     (words.drop 5).take 5 = ["היינו", "דשני", "האי", "ראש", "חדש"]) ∧
    ((0+7 : Nat) = 6+1 ∧ (3+4 : Nat) = 6+1 ∧ distinguish false 7 ∧ distinguish false 4) := by
  refine ⟨by decide, ?_⟩
  unfold distinguish
  decide

end Talmud.WhatChangesOnShekalim
