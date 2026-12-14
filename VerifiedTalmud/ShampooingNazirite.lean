import VerifiedTalmud.Catalog
/-! 42a:9–10. Rabbi Shimon permits an unintended act. The first flag marks that the falling hair is not intended, the second that it is inevitable; this sugya treats it as permitted only when not inevitable. ר"ש in the mishna is taken as Rabbi Shimon bar Yoḥai. Acts: 1 shampooing and separating, 2 combing. Rabba: the whole mishna is Rabbi Shimon, since one who combs intends to remove loose hairs, so combing is not an unintended act. -/
namespace Talmud.ShampooingNazirite
open Catalog

def paragraph9 : List String := ["גמ'", "חופף", "ומפספס", "מני", "ר\"ש", "היא", "דאמר", "דבר", "שאין", "מתכוין", "מותר", "אבל", "לא", "סורק", "אתאן", "לרבנן"]
def paragraph10 : List String := ["רישא", "ר\"ש", "וסיפא", "רבנן", "אמר", "רבה", "כולה", "ר\"ש", "היא", "כל", "הסורק", "להסיר", "נימין", "מדולדלות", "מתכוין:"]

def words : List String := paragraph9 ++ paragraph10
abbrev permitted (unintended inevitable : Bool) : Bool := unintended && !inevitable
abbrev intends (act : Nat) : Bool := act == 2
abbrev mayDo (act : Nat) : Bool := !intends act

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["מני", "ר\"ש"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 2 = ["אמר", "רבה"]) else
  false

theorem textualCase (u i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 1).take 10 = ["חופף", "ומפספס", "מני", "ר\"ש", "היא", "דאמר", "דבר", "שאין", "מתכוין", "מותר"]) ∧
    (permitted u i = true ↔ (u = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases i <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 25).take 6 = ["כל", "הסורק", "להסיר", "נימין", "מדולדלות", "מתכוין:"]) ∧
    (mayDo 1 = true ∧ mayDo 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShampooingNazirite
