import VerifiedTalmud.Catalog
/-! 18b:8–9. Code all the offerings as zero, the guilt offering as one and the burnt offering as two. The Rabbis, who say the guilt offering, are not modeled as a person. The two readings recorded in these lines differ. -/
namespace Talmud.ThatDayExclusions
open Catalog

def paragraph8 : List String := ["בשלמא", "לרבי", "אליעזר", "אמר", "קרא", "(במדבר", "ו,", "יא)", "וקדש", "את", "ראשו", "ביו'", "ההוא", "אע\"פ", "שלא", "הביא", "קרבנותיו", "ורבנן", "ההוא", "אע\"פ", "שלא", "הביא", "אשמו"]
def paragraph9 : List String := ["אלא", "רבי", "ישמעאל", "ההוא", "למה", "לי", "אמר", "לך", "ההוא", "אע\"פ", "שלא", "הביא", "עולתו", "ורבנן", "עולה", "לא", "בעי", "מיעוטא", "דורון", "בעלמא", "הוא"]

def words : List String := paragraph8 ++ paragraph9
abbrev excluded (p : Person) : Option Nat := if p = «rabbi-eliezer-b-hyrcanus» then some 0 else if p = «rabbi-yishmael-b-elisha» then some 2 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 1 = ["אליעזר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 4 = ["שלא", "הביא", "קרבנותיו", "ורבנן"]) ∧
    (excluded «rabbi-eliezer-b-hyrcanus» = some 0 ∧ excluded «rabbi-yishmael-b-elisha» = some 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 33).take 3 = ["שלא", "הביא", "עולתו"]) ∧
    (excluded «rabbi-eliezer-b-hyrcanus» ≠ excluded «rabbi-yishmael-b-elisha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThatDayExclusions
