import VerifiedTalmud.Catalog
/-! 32b:8–9. The first flag marks an animal that imparts impurity while alive, the second a carcass. The mishna teaches only a carcass that does not impart impurity while alive. The first flag marks cutting the gullet at the place of the earlier cut in the windpipe, the second that he cut the gullet. Cutting there disqualifies the animal by the slaughter itself; elsewhere something else disqualified it. -/
namespace Talmud.GulletCutAtTheSamePlace
open Catalog

def paragraph8 : List String := ["כי", "קתני", "נבלה", "דלא", "מטמאה", "מחיים", "אבל", "נבלה", "דמטמאה", "מחיים", "לא", "קתני"]
def paragraph9 : List String := ["רבי", "שמעון", "בן", "לקיש", "אמר", "כאן", "ששחט", "במקום", "חתך", "כאן", "ששחט", "שלא", "במקום", "חתך", "שחט", "במקום", "חתך", "נפסלה", "בשחיטה", "היא", "שלא", "במקום", "חתך", "כי", "דבר", "אחר", "גרם", "לה", "ליפסל", "דמיא"]

def words : List String := paragraph8 ++ paragraph9
abbrev listedAsCarcass (impureAlive carcass : Bool) : Bool := carcass && !impureAlive
abbrev disqualifiedBySlaughter (samePlace cutGullet : Bool) : Bool := samePlace && cutGullet

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 13).take 3 = ["שמעון", "בן", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["כי", "קתני", "נבלה", "דלא", "מטמאה", "מחיים"]) ∧
    (listedAsCarcass false c = c ∧ listedAsCarcass true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 4 = ["כאן", "ששחט", "במקום", "חתך"]) ∧
    (disqualifiedBySlaughter true c = c ∧ disqualifiedBySlaughter false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GulletCutAtTheSamePlace
