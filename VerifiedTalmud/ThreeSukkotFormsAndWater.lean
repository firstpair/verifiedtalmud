import VerifiedTalmud.Catalog
/-! 103b:15. Use the second, sixth and seventh days in order. Select the final mem, internal yod and final mem from the quoted forms. Normalize only the first mem, now in initial position. Compare the reconstructed spelling with the actual word in the passage. -/
namespace Talmud.ThreeSukkotFormsAndWater
open Catalog

def words : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "רבי", "יהודה", "בן", "בתירה", "אומר", "נאמר", "בשני", "ונסכיהם", "בששי", "ונסכיה", "בשביעי", "כמשפטם", "הרי", "מ\"ם", "יו\"ד", "מ\"ם", "מים", "מכאן", "רמז", "לניסוך", "מים", "מן", "התור'"]

abbrev forms := ((words.drop 12).take 6)
abbrev letters := ((forms[1]?.map String.toList).getD []).drop 6 ++ (((forms[3]?.map String.toList).getD []).drop 4).take 1 ++ ((forms[5]?.map String.toList).getD []).drop 5
abbrev normalizeMem (c : Char) := if c = 'ם' then 'מ' else c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-betera-(i)» then decide ((words.drop 6).take 4 = ["רבי", "יהודה", "בן", "בתירה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 11).take 7 = ["נאמר", "בשני", "ונסכיהם", "בששי", "ונסכיה", "בשביעי", "כמשפטם"]) ∧
    (letters = ['ם', 'י', 'ם']) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-betera-(i)» = true ∧
     (words.drop 18).take 5 = ["הרי", "מ\"ם", "יו\"ד", "מ\"ם", "מים"] ∧
     (words.drop 23).take 6 = ["מכאן", "רמז", "לניסוך", "מים", "מן", "התור'"]) ∧
    (((letters.take 1).map normalizeMem) ++ letters.drop 1 = ((words[22]?.map String.toList).getD [])) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeSukkotFormsAndWater
