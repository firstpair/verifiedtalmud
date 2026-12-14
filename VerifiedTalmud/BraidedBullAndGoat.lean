import VerifiedTalmud.Catalog
/-! 67b:14–16. Once they leave the wall of the courtyard, however much is burned; Rabbi Shimon, who waits for the fire to take most of them, is not named because the text abbreviates his name. The flags mark the view of Rabbi Shimon, leaving the wall, and burning most. No: skin and flesh stay together, as Rebbi learns from “skin and flesh and dung”; Rabbi Yoḥanan explains the braiding. The first flag marks a burnt offering, the second burning outside the camp. -/
namespace Talmud.BraidedBullAndGoat
open Catalog

def paragraph14 : List String := ["קלען", "במקלעות", "והוציאן", "לבית", "השריפה", "ומאימתי", "מטמאין", "בגדים", "משיצאו", "חוץ", "לחומת", "העזרה", "ר'", "שמעון", "אומר", "משיצית", "האור", "ברובן"]
def paragraph15 : List String := ["גמ׳", "והקטירן", "סלקא", "דעתך", "אלא", "אימא", "להקטירן", "על", "גבי", "מזבח"]
def paragraph16 : List String := ["קלען", "במקלעות", "אמר", "רבי", "יוחנן", "כמין", "קליעה", "תנא", "לא", "היה", "מנתחן", "ניתוח", "בשר", "עולה", "אלא", "עור", "על", "גבי", "בשר", "מנא", "הני", "מילי", "דתניא", "רבי", "אומר", "נאמר", "כאן", "עור", "ובשר", "ופרש", "ונאמר", "להלן", "(ויקרא", "טז,", "כז)", "עור", "ובשר", "ופרש"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev impureGarments (simeonView outsideWall burnedMost : Bool) := if simeonView then burnedMost else outsideWall
abbrev skinRemoved (burntOffering burnedOutside : Bool) := burntOffering && !burnedOutside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 3 = ["יוחנן", "כמין", "קליעה"]) else
  if p = «rabi» then decide ((words.drop 51).take 3 = ["רבי", "אומר", "נאמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 8).take 4 = ["משיצאו", "חוץ", "לחומת", "העזרה"]) ∧
    (impureGarments false true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 36).take 6 = ["לא", "היה", "מנתחן", "ניתוח", "בשר", "עולה"]) ∧
    (skinRemoved b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BraidedBullAndGoat
