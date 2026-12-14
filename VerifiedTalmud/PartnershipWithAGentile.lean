import VerifiedTalmud.Catalog
/-! 2b:19–21. A true flag marks a partnership that may lead the gentile to swear by his idol. Let v be the value of the offspring and h its half. One who received the animal gives h. One who gave it out gives v and may be fined up to ten times v. -/
namespace Talmud.PartnershipWithAGentile
open Catalog

def paragraph19 : List String := ["וליטעמיך", "המשתתף", "לו", "דלא", "קתני", "הכי", "נמי", "דרשאי", "והא", "אמר", "אבוה", "דשמואל", "אסור", "לאדם", "שיעשה", "שותפות", "עם", "העובד", "כוכבים", "שמא", "יתחייב", "לו", "שבועה", "ונשבע", "לו", "בשם", "עבודת", "כוכבים", "שלו", "והתורה", "אמרה", "לא", "ישמע", "על", "פיך"]
def paragraph20 : List String := ["אלא", "תנא", "מכירה", "והוא", "הדין", "לשותפות", "ה\"נ", "תנא", "מכירה", "והוא", "הדין", "לקבלנות", "ומאי", "שנא", "מכירה", "דנקט", "דעיקר", "מכירה", "היא"]
def paragraph21 : List String := ["תא", "שמע", "רבי", "יהודה", "אומר", "המקבל", "בהמה", "מן", "העובד", "כוכבים", "וילדה", "מעלין", "אותו", "בשוויו", "ונותן", "חצי", "דמיו", "לכהן", "והנותן", "בקבלה", "אע\"פ", "שאינו", "רשאי", "קונסין", "אותו", "עד", "עשרה", "בדמיו", "ונותן", "כל", "דמיו", "לכהן"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev partnershipAllowed (mayLeadToOath : Bool) := !mayLeadToOath

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 10).take 2 = ["אבוה", "דשמואל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 56).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 7 = ["אסור", "לאדם", "שיעשה", "שותפות", "עם", "העובד", "כוכבים"]) ∧
    (partnershipAllowed m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v h : Nat) :
    (inPassage «avuha-di-shmuel» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 68).take 4 = ["ונותן", "חצי", "דמיו", "לכהן"] ∧
     (words.drop 77).take 9 = ["קונסין", "אותו", "עד", "עשרה", "בדמיו", "ונותן", "כל", "דמיו", "לכהן"]) ∧
    (v = 2 * h → v - h = h ∧ v ≤ 10 * v) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PartnershipWithAGentile
