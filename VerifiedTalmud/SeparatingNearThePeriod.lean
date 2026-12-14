import VerifiedTalmud.Catalog
/-! 18b:8–10. The first flag records that he separates near the expected time, the second that his sons are like Aaron’s. The word “even” makes the second flag irrelevant. Either separating near the expected time or reciting havdala over wine. Rabbi Yehoshua ben Levi names a different reward, sons fit to give rulings. -/
namespace Talmud.SeparatingNearThePeriod
open Catalog

def paragraph8 : List String := ["א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחאי", "כל", "שאינו", "פורש", "מאשתו", "סמוך", "לוסתה", "אפילו", "הויין", "לו", "בנים", "כבני", "אהרן", "מתים", "דכתיב", "והזרתם", "את", "בני", "ישראל", "מטומאתם", "והדוה", "בנדתה", "וסמיך", "ליה", "אחרי", "מות"]
def paragraph9 : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "כל", "הפורש", "מאשתו", "סמוך", "לוסתה", "הויין", "לו", "בנים", "זכרים", "דכתיב", "(ויקרא", "יא,", "מז)", "להבדיל", "בין", "הטמא", "ובין", "הטהור", "וסמיך", "ליה", "אשה", "כי", "תזריע", "וילדה", "זכר", "רבי", "יהושע", "בן", "לוי", "אמר", "הויין", "לו", "בנים", "ראויין", "להוראה", "דכתיב", "(ויקרא", "י,", "י)", "להבדיל", "ולהורות"]
def paragraph10 : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "כל", "המבדיל", "על", "היין", "במוצאי", "שבתות", "הויין", "לו", "בנים", "זכרים", "דכתיב", "להבדיל", "בין", "הקדש", "ובין", "החול", "וכתיב", "התם", "להבדיל", "בין", "הטמא", "ובין", "הטהור", "וסמיך", "ליה", "אשה", "כי", "תזריע", "רבי", "יהושע", "בן", "לוי", "אמר", "בנים", "ראוין", "להוראה", "דכתיב", "להבדיל", "ולהורות"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev sonsLive (separates sonsLikeAarons : Bool) := separates
abbrev maleChildren (separatesNearPeriod havdalaOnWine : Bool) := separatesNearPeriod || havdalaOnWine

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 3 = ["שמעון", "בן", "יוחאי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 34).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 65).take 5 = ["רבי", "יהושע", "בן", "לוי", "אמר"]) else
  if p = «aaron» then decide ((words.drop 17).take 2 = ["כבני", "אהרן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 13).take 7 = ["אפילו", "הויין", "לו", "בנים", "כבני", "אהרן", "מתים"]) ∧
    (sonsLive false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 45).take 4 = ["הויין", "לו", "בנים", "זכרים"]) ∧
    (maleChildren s h = false ↔ s = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.SeparatingNearThePeriod
