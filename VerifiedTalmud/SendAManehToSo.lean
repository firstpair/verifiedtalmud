import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 14b:11–12. Opinion 0 is theirs, 1 Rabbi Meir’s, 2 the Sages’; outcome 0 means the sender’s heirs, 1 the recipient’s, 2 divide. Rabbi Natan is taken as Rabbi Natan the Babylonian. Rabbi Meir: it is a mitzva to fulfill the words of the dead, so the money goes to the recipient’s side; the Sages: they divide. -/
namespace Talmud.SendAManehToSo
open Catalog

def paragraph11 : List String := ["לימא", "הולך", "כזכי", "תנאי", "היא", "דתניא", "הולך", "מנה", "לפלוני", "והלך", "ובקשו", "ולא", "מצאו", "יחזרו", "למשלח", "מת", "משלח", "ר'", "נתן", "ור'", "יעקב", "אמרו", "יחזרו", "ליורשי", "משלח", "ויש", "אומרים", "ליורשי", "מי", "שנשתלחו", "לו"]
def paragraph12 : List String := ["ר'", "יהודה", "הנשיא", "אמר", "משום", "ר'", "יעקב", "שאמר", "משום", "ר\"מ", "מצוה", "לקיים", "דברי", "המת", "וחכ\"א", "יחלוקו", "וכאן", "אמרו", "כל", "מה", "שירצה", "שליח", "יעשה", "א\"ר", "שמעון", "הנשיא", "על", "ידי", "היה", "מעשה", "ואמרו", "יחזרו", "ליורשי", "משלח"]

def words : List String := paragraph11 ++ paragraph12
abbrev goesTo (opinion : Nat) : Nat := if opinion == 0 then 0 else if opinion == 1 then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 18).take 1 = ["נתן"]) else
  if p = «rabi» then decide ((words.drop 32).take 2 = ["יהודה", "הנשיא"]) else
  if p = «rabbi-meir» then decide ((words.drop 40).take 1 = ["ר\"מ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-gittin-14b» then decide ((paragraph11.drop 19).take 2 = ["ור'", "יעקב"]) else
  if p = «rabbi-shimon-hanasi-gittin» then decide ((paragraph12.drop 24).take 2 = ["שמעון", "הנשיא"]) else
  false

theorem textualCase  :
    (participant «rabbi-yaakov-gittin-14b» = true ∧
     participant «rabbi-shimon-hanasi-gittin» = true) ∧
    ((inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 6 = ["ור'", "יעקב", "אמרו", "יחזרו", "ליורשי", "משלח"]) ∧
    (goesTo 0 = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yaakov-gittin-14b» = true ∧
     participant «rabbi-shimon-hanasi-gittin» = true) ∧
    ((inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 6 = ["מצוה", "לקיים", "דברי", "המת", "וחכ\"א", "יחלוקו"]) ∧
    (goesTo 1 = 1 ∧ goesTo 2 = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SendAManehToSo
