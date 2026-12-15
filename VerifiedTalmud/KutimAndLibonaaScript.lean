import VerifiedTalmud.Catalog
/-! 21b:23. The Samaritans. The first flag says the group is the Samaritans, the second that it is Israel, who took the Ashurit script; only the commoners kept Ivrit. The Libona’a script. The first flag says the script is Libona’a, the second that it is Ashurit; Ivrit is the first and not the second. -/
namespace Talmud.KutimAndLibonaaScript
open Catalog

def words : List String := ["מאן", "הדיוטות", "אמר", "רב", "חסדא", "כותאי", "מאי", "כתב", "עברית", "אמר", "רב", "חסדא", "כתב", "ליבונאה"]

abbrev leftWithIvrit (samaritan israelite : Bool) : Bool := samaritan && !israelite
abbrev ivritScript (libonaa ashurit : Bool) : Bool := libonaa && !ashurit

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 4 = ["אמר", "רב", "חסדא", "כותאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 6 = ["מאן", "הדיוטות", "אמר", "רב", "חסדא", "כותאי"]) ∧
    (leftWithIvrit true false = true ∧ leftWithIvrit s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 6).take 8 = ["מאי", "כתב", "עברית", "אמר", "רב", "חסדא", "כתב", "ליבונאה"]) ∧
    (ivritScript true false = true ∧ ivritScript l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.KutimAndLibonaaScript
