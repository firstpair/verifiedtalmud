import VerifiedTalmud.Catalog
/-! 35b:8–9. Count the blasts already sounded on Friday afternoon. He heard that one may still light after the sixth, the last; the challenge that follows is not modeled. The first flag marks a shofar of an individual, the second that it is fit for a permitted use. An individual’s shofar may be moved, and Abaye names the use: it is fit for giving water to drink; a communal one may not. The rabbi who answers (Rav Yosef or Rav Yosei, the text is emended) is not named. -/
namespace Talmud.SixBlastsAndTheIndividualsShofar
open Catalog

def paragraph8 : List String := ["א\"ר", "יוסי", "(בר)", "חנינא", "שמעתי", "שאם", "בא", "להדליק", "אחר", "שש", "תקיעות", "מדליק", "שהרי", "נתנו", "חכמים", "שיעור", "לחזן", "הכנסת", "להוליך", "שופרו", "לביתו", "אמר", "לו", "אם", "כן", "נתת", "דבריך", "לשיעורין", "אלא", "מקום", "צנוע", "יש", "לו", "לחזן", "הכנסת", "בראש", "גגו", "ששם", "מניח", "שופרו", "לפי", "שאין", "מטלטלין", "לא", "את", "השופר", "ולא", "את", "החצוצרות"]
def paragraph9 : List String := ["והתניא", "שופר", "מיטלטל", "וחצוצרות", "אינם", "מיטלטלין", "אמר", "רב", "(יוסי)", "לא", "קשיא", "כאן", "ביחיד", "כאן", "בצבור", "א\"ל", "אביי", "וביחיד", "למאי", "חזי", "הואיל", "וראוי", "לגמע", "בו", "מים"]

def words : List String := paragraph8 ++ paragraph9
abbrev mayLight (blastsSounded : Nat) : Bool := decide (blastsSounded ≤ 6)
abbrev movable (individual fitForUse : Bool) := individual && fitForUse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 0).take 4 = ["א\"ר", "יוסי", "(בר)", "חנינא"]) else
  if p = «abaye» then decide ((words.drop 64).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 8 = ["שמעתי", "שאם", "בא", "להדליק", "אחר", "שש", "תקיעות", "מדליק"]) ∧
    (mayLight 6 = true ∧ mayLight 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 69).take 5 = ["הואיל", "וראוי", "לגמע", "בו", "מים"]) ∧
    (movable true true = true ∧ movable false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SixBlastsAndTheIndividualsShofar
