import VerifiedTalmud.Catalog
/-! 47b:3. The three flags stand for three of the signs taught by different sages. Following all of them stringently means any one suffices. Rav Huna explains the sign called the palm. It is taken as the first flag. -/
namespace Talmud.PalmRulingStringent
open Catalog

def words : List String := ["מאי", "כף", "אמר", "רב", "הונא", "מקום", "תפוח", "יש", "למעלה", "מאותו", "מקום", "כיון", "שמגדלת", "מתמעך", "והולך", "שאלו", "את", "רבי", "הלכה", "כדברי", "מי", "שלח", "להו", "כדברי", "כולן", "להחמיר"]

abbrev mature (a b c : Bool) := a || b || c

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 4).take 1 = ["הונא"]) else
  if p = «rabi» then decide ((words.drop 15).take 3 = ["שאלו", "את", "רבי"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 23).take 3 = ["כדברי", "כולן", "להחמיר"]) ∧
    (mature a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 5).take 6 = ["מקום", "תפוח", "יש", "למעלה", "מאותו", "מקום"] ∧
     (words.drop 11).take 4 = ["כיון", "שמגדלת", "מתמעך", "והולך"]) ∧
    (mature true b c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.PalmRulingStringent
