import VerifiedTalmud.Catalog
/-! 13a:17. Treat the four characteristics as independent tests. Appending the nonpartnership condition narrows the first three precisely where all three hold and there is a partnership. The final seven words of this paragraph match the first three descriptions of the tithe, leaving the separate partnership phrase outside this repeated block. The check is bounded by this paragraph. -/
namespace Talmud.ShimonAndTheScopeOfTheTitheAnalogy
open Catalog

def words : List String := ["אמר", "ר\"ש", "והרי", "מעשר", "בכלל", "היה", "ולמה", "יצא", "לומר", "לך", "מה", "מעשר", "קרבן", "יחיד", "וקרבן", "מזבח", "ודבר", "שבא", "בחובה", "ודבר", "שאינו", "בשותפות", "אף", "כל", "קרבן", "יחיד", "וקרבן", "מזבח", "ודבר", "שבא", "בחובה"]

def extendsTo (individual altar mandatory shared : Bool) := individual && altar && mandatory && !shared

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (i a m p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 12 = ["מה", "מעשר", "קרבן", "יחיד", "וקרבן", "מזבח", "ודבר", "שבא", "בחובה", "ודבר", "שאינו", "בשותפות"]) ∧
    (extendsTo i a m p ≠ (i && a && m) ↔ i = true ∧ a = true ∧ m = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> cases m <;> cases p <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["קרבן", "יחיד", "וקרבן", "מזבח", "ודבר", "שבא", "בחובה"] ∧
     (words.drop 22).take 9 = ["אף", "כל", "קרבן", "יחיד", "וקרבן", "מזבח", "ודבר", "שבא", "בחובה"]) ∧
    ((words.drop 12).take 7 = words.drop (words.length-7) ∧ 19 < words.length-7) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonAndTheScopeOfTheTitheAnalogy
