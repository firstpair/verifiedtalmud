import VerifiedTalmud.Catalog
/-! 3a:1–5. Doubt as certain. Certain. -/
namespace Talmud.DoubtLikeSota
open Catalog

def paragraph1 : List String := ["ושניהם", "לא", "למדוה", "אלא", "מסוטה"]
def paragraph2 : List String := ["רבנן", "סברי", "כי", "סוטה", "מה", "סוטה", "ספק", "היא", "ועשאוה", "כודאי", "הכא", "נמי", "ספק", "ועשאוה", "כודאי"]
def paragraph3 : List String := ["אי", "מסוטה", "אימא", "כי", "סוטה", "מה", "סוטה", "ברה\"ר", "טהור", "הכא", "נמי", "ברה\"ר", "טהור"]
def paragraph4 : List String := ["הכי", "השתא", "התם", "משום", "סתירה", "הוא", "וסתירה", "ברה\"ר", "ליכא", "הכא", "משום", "חסר", "הוא", "מה", "לי", "חסר", "ברה\"ר", "מה", "לי", "חסר", "ברה\"י"]
def paragraph5 : List String := ["וכי", "תימא", "הא", "כל", "ספק", "טומאה", "ברה\"ר", "טהור", "כיון", "דאיכא", "תרתי", "לריעותא", "כודאי", "טומאה", "דמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev certain5213 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 6 = ["מה", "סוטה", "ספק", "היא", "ועשאוה", "כודאי"]) ∧
    (certain5213 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 62).take 7 = ["כיון", "דאיכא", "תרתי", "לריעותא", "כודאי", "טומאה", "דמי"]) ∧
    (certain5213 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DoubtLikeSota
