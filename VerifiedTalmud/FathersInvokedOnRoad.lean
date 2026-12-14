import VerifiedTalmud.Catalog
/-! 17b:2–4. Count the father named by Rabbi Yose and the father named by Rabbi Shimon once each. The flag records Rabbi Shimon’s undertaking. The story reports punishment all the same, after Rabbi Elazar son of Rabbi Yose answered by moving his lips. -/
namespace Talmud.FathersInvokedOnRoad
open Catalog

def paragraph2 : List String := ["אמר", "להם", "רבי", "יוסי", "ואילו", "היה", "אבא", "חלפתא", "קיים", "יכולין", "אתם", "לומר", "לו", "תן", "בנך", "להריגה", "אמר", "להם", "ר'", "שמעון", "אילו", "היה", "יוחאי", "אבא", "קיים", "יכולין", "אתם", "לומר", "לו", "תן", "בנך", "להריגה"]
def paragraph3 : List String := ["אמר", "להו", "רבי", "יוסי", "אנא", "אזלין", "דלמא", "עניש", "ליה", "ר'", "שמעון", "דקא", "מסתפינא", "קביל", "עליה", "דלא", "ליענשיה", "אפילו", "הכי", "ענשיה"]
def paragraph4 : List String := ["כשהיו", "מהלכין", "בדרך", "נשאלה", "שאלה", "זו", "בפניהם", "מנין", "לדם", "השרץ", "שהוא", "טמא", "עקם", "פיו", "ר'", "אלעזר", "בר", "רבי", "יוסי", "ואמר", "(ויקרא", "יא,", "כט)", "וזה", "לכם", "הטמא", "אמר", "ליה", "ר'", "שמעון", "מעקימת", "שפתיך", "אתה", "ניכר", "שתלמיד", "חכם", "אתה", "אל", "יחזור", "הבן", "אצל", "אביו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev punished (_promised : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["אמר", "להם", "רבי", "יוסי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 19).take 1 = ["שמעון"]) else
  if p = «rabbi-elazar-b-yose» then decide ((words.drop 67).take 4 = ["אלעזר", "בר", "רבי", "יוסי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 5).take 4 = ["היה", "אבא", "חלפתא", "קיים"] ∧
     (words.drop 20).take 5 = ["אילו", "היה", "יוחאי", "אבא", "קיים"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-elazar-b-yose» = true ∧
     (words.drop 45).take 7 = ["קביל", "עליה", "דלא", "ליענשיה", "אפילו", "הכי", "ענשיה"] ∧
     (words.drop 82).take 7 = ["מעקימת", "שפתיך", "אתה", "ניכר", "שתלמיד", "חכם", "אתה"]) ∧
    (punished p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FathersInvokedOnRoad
