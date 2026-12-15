import VerifiedTalmud.Catalog
/-! 49b:6–7. Grade 0 is inferior land, 1 intermediate. The flags say the ruling follows Rabbi Meir, and that the claimant is an ordinary creditor. Rabbi Yehuda: inferior land; Rabbi Meir: intermediate. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. The first flag says the husband consents, the second that the wife consents. Rabbi Shimon’s alternative reason: she goes out with or without her consent, he sends her out only with his. -/
namespace Talmud.KetubbaFromInferiorLand
open Catalog

def paragraph6 : List String := ["כתובת", "אשה", "בזיבורית", "דברי", "ר'", "יהודה", "ר\"מ", "אומר", "בבינונית", "אמר", "ר\"ש", "מפני", "מה", "אמרו", "כתובת", "אשה", "בזיבורית", "שיותר", "ממה", "שהאיש", "רוצה", "לישא", "האשה", "רוצה", "לינשא"]
def paragraph7 : List String := ["דבר", "אחר", "אשה", "יוצאה", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציאה", "אלא", "לרצונו"]

def words : List String := paragraph6 ++ paragraph7
abbrev ketubbaGrade (meirView : Bool) (creditor : Bool) : Nat := if creditor || meirView then 1 else 0
abbrev marriageEnds (husbandConsents wifeConsents : Bool) : Bool := husbandConsents

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["ר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["ר\"מ"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 10).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 9 = ["כתובת", "אשה", "בזיבורית", "דברי", "ר'", "יהודה", "ר\"מ", "אומר", "בבינונית"]) ∧
    (ketubbaGrade false false = 0 ∧ ketubbaGrade true false = 1 ∧ ketubbaGrade false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 27).take 10 = ["אשה", "יוצאה", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציאה", "אלא", "לרצונו"]) ∧
    (marriageEnds a b = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.KetubbaFromInferiorLand
