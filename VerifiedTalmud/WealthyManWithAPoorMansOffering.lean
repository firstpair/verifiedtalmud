import VerifiedTalmud.Catalog
/-! 41a:13–14. A wealthy man who defiled the Temple and brought a poor man’s offering has not fulfilled his obligation. The flags mark wealth and a poor man’s offering. Rabbi Hoshaya is the Amora catalogued as Rabbi Oshaya, teacher of Rabbi Elazar’s generation. The designation binds because he made it while still poor; a designation made only after he became rich would not. -/
namespace Talmud.WealthyManWithAPoorMansOffering
open Catalog

def paragraph13 : List String := ["אמר", "רב", "ששת", "ותסברא", "והאמר", "ר'", "אלעזר", "אמר", "ר'", "הושעיא", "מטמא", "מקדש", "עשיר", "והביא", "קרבן", "עני", "לא", "יצא", "וכיון", "דלא", "יצא", "היכי", "קבע"]
def paragraph14 : List String := ["אלא", "מאי", "אית", "לך", "למימר", "שכבר", "אמר", "מעניותו", "ה\"נ", "שכבר", "אמר", "משע'", "הפרשה"]

def words : List String := paragraph13 ++ paragraph14
abbrev fulfills (wealthy poorOffering : Bool) : Bool := !(wealthy && poorOffering)
abbrev designationBinds (saidWhilePoor nowRich : Bool) : Bool := saidWhilePoor || !nowRich

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 1).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 9).take 1 = ["הושעיא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 8 = ["מטמא", "מקדש", "עשיר", "והביא", "קרבן", "עני", "לא", "יצא"]) ∧
    (fulfills true true = false ∧ fulfills false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 23).take 8 = ["אלא", "מאי", "אית", "לך", "למימר", "שכבר", "אמר", "מעניותו"]) ∧
    (designationBinds true r = true ∧ designationBinds false true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.WealthyManWithAPoorMansOffering
