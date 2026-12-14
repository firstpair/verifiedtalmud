import VerifiedTalmud.Catalog
/-! 41a:8–9. Number the foods by their place in the verse; the olive stands sixth. A food placed earlier in the verse is blessed first. Rabbi Yitzḥak, the alternative attribution, is not linked because the name has several bearers. On Rabbi Ḥanan’s view the verse teaches measures, not an order of blessings, so it fixes no precedence between any two foods. The catalog entry for Rabbi Ḥanan uses the Jerusalem Talmud spelling of the same Sage. -/
namespace Talmud.VerseOrderAndBlessings
open Catalog

def paragraph8 : List String := ["דאמר", "רב", "יוסף", "ואיתימא", "רבי", "יצחק", "כל", "המוקדם", "בפסוק", "זה", "מוקדם", "לברכה", "שנאמר", "(דברים", "ח,", "ח)", "ארץ", "חטה", "ושעורה", "וגפן", "ותאנה", "ורמון", "ארץ", "זית", "שמן", "ודבש"]
def paragraph9 : List String := ["ופליגא", "דרבי", "חנן", "דא\"ר", "חנן", "כל", "הפסוק", "כולו", "לשיעורין", "נאמר"]

def words : List String := paragraph8 ++ paragraph9
abbrev blessFirstBy (measuresOnly : Bool) (a b : Nat) : Option Nat := if measuresOnly then none else some (min a b)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rebbi-hanan» then decide ((words.drop 27).take 2 = ["דרבי", "חנן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rebbi-hanan» = true ∧
     (words.drop 6).take 6 = ["כל", "המוקדם", "בפסוק", "זה", "מוקדם", "לברכה"]) ∧
    (n ≤ 6 → blessFirstBy false n 6 = some n) := by
  refine ⟨by decide, ?_⟩
  (intro h; simp [blessFirstBy] <;> omega)

theorem consequence (a b : Nat) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rebbi-hanan» = true ∧
     (words.drop 31).take 5 = ["כל", "הפסוק", "כולו", "לשיעורין", "נאמר"]) ∧
    (blessFirstBy true a b = none) := by
  refine ⟨by decide, ?_⟩
  simp [blessFirstBy]

end Talmud.VerseOrderAndBlessings
