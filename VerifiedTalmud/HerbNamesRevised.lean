import VerifiedTalmud.Catalog
/-! 128a:14–15. Number the herbs 0, 1 and 2 in the order listed, and let a gloss equal to the number mean the name first given. The first list leaves the third under its own name. The seller’s herb turned out to be another plant, numbered 3. Only the third identification changes. -/
namespace Talmud.HerbNamesRevised
open Catalog

def paragraph14 : List String := ["וכן", "באמיתא", "וכן", "בפיגם", "וכן", "בשאר", "מיני", "תבלין", "מאי", "אמיתא", "ניניא", "סיאה", "אמר", "רב", "יהודה", "(סיאה)", "צתרי", "אזוב", "אברתא", "קורנית", "קורניתא", "שמה"]
def paragraph15 : List String := ["והא", "ההוא", "דאמר", "להו", "מאן", "בעי", "קורניתא", "ואישתכח", "חשי", "אלא", "סיאה", "צתרי", "אזוב", "אברתא", "קורניתא", "חשי:"]

def words : List String := paragraph14 ++ paragraph15
abbrev gloss (revised : Bool) (herb : Nat) : Nat := if herb = 2 && revised then 3 else herb

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 13).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 19).take 3 = ["קורנית", "קורניתא", "שמה"]) ∧
    (gloss false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 2 = ["ואישתכח", "חשי"]) ∧
    (gloss true 2 = 3 ∧ gloss true 0 = gloss false 0 ∧ gloss true 1 = gloss false 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HerbNamesRevised
