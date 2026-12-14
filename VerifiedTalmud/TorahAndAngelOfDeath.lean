import VerifiedTalmud.Catalog
/-! 5a:15–17. A true flag means death still rules. He holds that Israel accepted the Torah so that the angel of death would not rule over them. Count the poor man, the blind, the leper and the childless as one each. -/
namespace Talmud.TorahAndAngelOfDeath
open Catalog

def paragraph15 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "רבי", "יוסי", "אומר", "לא", "קיבלו", "ישראל", "את", "התורה", "אלא", "כדי", "שלא", "יהא", "מלאך", "המות", "שולט", "בהן", "שנאמר", "(תהלים", "פב,", "ו)", "אני", "אמרתי", "אלהים", "אתם", "ובני", "עליון", "כלכם", "חבלתם", "מעשיכם", "אכן", "כאדם", "תמותון"]
def paragraph16 : List String := ["ורבי", "יוסי", "נמי", "הכתיב", "למען", "ייטב", "להם", "ולבניהם", "עד", "עולם", "טובה", "הוא", "דהויא", "הא", "מיתה", "איכא", "(רבי", "יוסי)", "אמר", "לך", "כיון", "דליכא", "מיתה", "אין", "לך", "טובה", "גדולה", "מזו"]
def paragraph17 : List String := ["ות\"ק", "נמי", "הכתיב", "אכן", "כאדם", "תמותון", "מאי", "מיתה", "עניות", "דאמר", "מר", "ארבעה", "חשובים", "כמתים", "אלו", "הן", "עני", "סומא", "ומצורע", "ומי", "שאין", "לו", "בנים"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev greatestGood (deathRemains : Bool) := !deathRemains

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 58).take 8 = ["כיון", "דליכא", "מיתה", "אין", "לך", "טובה", "גדולה", "מזו"]) ∧
    (greatestGood d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 77).take 12 = ["ארבעה", "חשובים", "כמתים", "אלו", "הן", "עני", "סומא", "ומצורע", "ומי", "שאין", "לו", "בנים"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TorahAndAngelOfDeath
