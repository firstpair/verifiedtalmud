import VerifiedTalmud.Catalog
/-! 51b:1. The first flag marks one who himself saw Rabbi Shimon ben Yoḥai eat them, the second that the student is with his teacher. The student may eat only in his teacher’s presence. The flags are as before. He saw Rabbi Shimon ben Yoḥai eat them, and Rabbi Shimon is worthy to be relied on whether or not he is present. -/
namespace Talmud.AfterGrowthsInMyPresenceOnly
open Catalog

def words : List String := ["ונטל", "ספיחי", "כרוב", "ואכל", "ונתן", "לי", "ואמר", "לי", "בני", "בפני", "אכול", "שלא", "בפני", "לא", "תאכל", "אני", "שראיתי", "את", "ר\"ש", "בן", "יוחי", "שאכל", "כדי", "הוא", "ר'", "שמעון", "בן", "יוחי", "לסמוך", "עליו", "בפניו", "ושלא", "בפניו", "אתה", "בפני", "אכול", "שלא", "בפני", "לא", "תאכל"]

abbrev mayEat (sawHim inPresence : Bool) : Bool := sawHim || inPresence

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 4 = ["ר'", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["בפני", "אכול", "שלא", "בפני", "לא", "תאכל"]) ∧
    (mayEat false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 11 = ["כדי", "הוא", "ר'", "שמעון", "בן", "יוחי", "לסמוך", "עליו", "בפניו", "ושלא", "בפניו"]) ∧
    (mayEat true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AfterGrowthsInMyPresenceOnly
