import VerifiedTalmud.Catalog
/-! 60a:6–7. The flags mark mixing at the presses and that the mixing improves the wine. Rabbi Elazar: any “in truth they said” is established halakha; here harsh wine may be mixed into mild since it improves it. Same flags. Rav Naḥman (ben Ya’akov; ר"נ): it was taught only at the presses. -/
namespace Talmud.MixingWinesAtPressTime
open Catalog

def paragraph6 : List String := ["באמת", "אמרו", "ביין", "התירו", "לערב", "קשה", "ברך", "מפני", "שהוא", "משביחו", "(וכו'):", "א\"ר", "אלעזר", "עדא", "אמרה", "כל", "באמת", "אמרו", "הלכה", "היא"]
def paragraph7 : List String := ["אמר", "ר\"נ", "ובין", "הגיתות", "שנו"]

def words : List String := paragraph6 ++ paragraph7
abbrev mixAllowed (atPresses improves : Bool) : Bool := atPresses && improves

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 1 = ["אלעזר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 21).take 1 = ["ר\"נ"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 13).take 7 = ["עדא", "אמרה", "כל", "באמת", "אמרו", "הלכה", "היא"]) ∧
    (mixAllowed true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 22).take 3 = ["ובין", "הגיתות", "שנו"]) ∧
    (mixAllowed false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.MixingWinesAtPressTime
