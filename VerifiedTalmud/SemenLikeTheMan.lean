import VerifiedTalmud.Catalog
/-! 42a:14. Issue 0 is whether semen still inside her makes her impure as it would outside, issue 1 negating her count of clean days, issue 2 impurity in any amount; the flag marks semen still inside. Rabbi Shimon applies “like the man” only to issue 0: inside she is not impure. ר״ש in this baraita discussion is taken to be Rabbi Shimon bar Yoḥai. For negating the count and for impurity in any amount, she is treated as one who sees a discharge, so “like the man” does not apply. -/
namespace Talmud.SemenLikeTheMan
open Catalog

def words : List String := ["אמר", "ליה", "שפיר", "אמרי", "לך", "עד", "כאן", "לא", "קאמר", "ר\"ש", "דיה", "כבועלה", "אלא", "לטמא", "בפנים", "כבחוץ", "אבל", "לסתור", "ולטמא", "בכל", "שהוא", "רואה", "הויא"]

abbrev likeTheMan (issue : Nat) (inside : Bool) : Bool := decide (issue = 0) && inside

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["ר\"ש", "דיה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 6 = ["דיה", "כבועלה", "אלא", "לטמא", "בפנים", "כבחוץ"]) ∧
    (likeTheMan 0 i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 7 = ["אבל", "לסתור", "ולטמא", "בכל", "שהוא", "רואה", "הויא"]) ∧
    (likeTheMan 1 true = false ∧ likeTheMan 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SemenLikeTheMan
