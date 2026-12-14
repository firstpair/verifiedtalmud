import VerifiedTalmud.Catalog
/-! 54a:12–14. Rabbi Eliezer says yes; the Sages say no. Rabbi, who decides between them, is cited only by abbreviation and not modeled. On Shabbat, for consecrated property, payment of the principal redeems even without the fifth, for Shabbat delight and because the treasurers demand payment. -/
namespace Talmud.RedeemingConsecrationWithoutTheFifth
open Catalog

def paragraph12 : List String := ["ובהקדש", "לא", "פליגי", "והתניא", "נתן", "את", "הקרן", "ולא", "נתן", "לו", "את", "החומש", "ר'", "אליעזר", "אומר", "חילל", "וחכמים", "אומרים", "לא", "חילל", "א\"ר", "נראין", "דברי", "ר'", "אליעזר", "בהקדש", "ודברי", "חכמים", "במעשר"]
def paragraph13 : List String := ["מדאמר", "נראין", "דברי", "רבי", "אליעזר", "בהקדש", "מכלל", "דפליג", "אפילו", "במעשר", "מדקאמר", "נראין", "דברי", "חכמים", "במעשר", "מכלל", "דאינהו", "פליגי", "אפי'", "בהקדש"]
def paragraph14 : List String := ["אלא", "אי", "אתמר", "הכי", "אתמר", "א\"ר", "יוחנן", "הכל", "מודים", "בשבת", "בהקדש", "שחילל", "חדא", "דכתיב", "(ישעיהו", "נח,", "יג)", "וקראת", "לשבת", "עונג", "ועוד", "הואיל", "וגזברין", "תובעין", "אותו", "בשוק"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev redeemedEliezer (principal fifth : Bool) := principal
abbrev redeemedSages (principal fifth : Bool) := principal && fifth
abbrev redeemedOnShabbat (shabbat principal fifth : Bool) := principal && (fifth || shabbat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 13).take 3 = ["אליעזר", "אומר", "חילל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 55).take 3 = ["יוחנן", "הכל", "מודים"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 7 = ["אליעזר", "אומר", "חילל", "וחכמים", "אומרים", "לא", "חילל"]) ∧
    (redeemedEliezer true f = true ∧ redeemedSages true false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 56).take 5 = ["הכל", "מודים", "בשבת", "בהקדש", "שחילל"]) ∧
    (redeemedOnShabbat true true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RedeemingConsecrationWithoutTheFifth
