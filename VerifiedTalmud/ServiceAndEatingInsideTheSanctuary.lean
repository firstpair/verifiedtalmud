import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8b:17, 8b:18. Assume the service relationship identified on the next side. Where the courtyard is permitted, permission for the principal site follows independently of an additional verse. In the described siege the ordinary site is unavailable. Assume consumption in the courtyard is lawful in itself. Eating in the master’s place requires explicit authorization, unlike service there. -/
namespace Talmud.ServiceAndEatingInsideTheSanctuary
open Catalog

def paragraph17 : List String := ["גופא", "א\"ר", "יוחנן", "שלמים", "ששחטן", "בהיכל", "כשרין", "שנאמר", "ושחטו", "פתח", "אהל", "מועד", "ולא", "יהא", "טפל", "חמור", "מן", "העיקר"]
def paragraph18 : List String := ["מיתיבי", "ר'", "יהודה", "בן", "בתירא", "אומר", "מנין", "שאם", "הקיפו", "עובדי", "כוכבים", "את", "העזרה", "שהכהנים", "נכנסין", "להיכל", "ואוכלין", "בקדשי", "קדשים", "ושירי", "מנחות", "ת\"ל"]
def context9ap1 : List String := ["(במדבר", "יח,", "י)", "בקדש", "הקדשים", "תאכלנו"]
def context9ap2 : List String := ["והא", "למה", "לי", "קרא", "לימא", "בחצר", "אהל", "מועד", "יאכלוה", "ולא", "יהא", "טפל", "חמור", "מן", "העיקר"]
def context9ap3 : List String := ["עבודה", "דאדם", "עובד", "במקום", "רבו", "אמרינן", "שלא", "יהא", "טפל", "חמור", "מן", "העיקר", "אכילה", "שאין", "אדם", "אוכל", "במקום", "רבו", "טעמא", "דכתב", "קרא", "הא", "לא", "כתב", "קרא", "לא", "יהא", "טפל", "חמור", "מן", "העיקר", "לא", "אמרי'"]
def words : List String := paragraph17 ++ paragraph18

def inside (service courtyardAllowed explicitPermission : Bool) :=
  (service && courtyardAllowed) || explicitPermission

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["יוחנן", "שלמים"]) else
  if p = «yehuda-ben-beteira-unspecified» then decide ((words.drop 20).take 3 = ["יהודה", "בן", "בתירא"]) else
  false

theorem service (e c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context9ap3.drop 0).take 5 = ["עבודה", "דאדם", "עובד", "במקום", "רבו"] ∧
     (words.drop 3).take 4 = ["שלמים", "ששחטן", "בהיכל", "כשרין"] ∧
     (words.drop 12).take 6 = ["ולא", "יהא", "טפל", "חמור", "מן", "העיקר"]) ∧
    (inside true true e = true ∧ (inside true c false = true ↔ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

theorem eating (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yehuda-ben-beteira-unspecified» = true ∧
     (context9ap1.drop 3).take 3 = ["בקדש", "הקדשים", "תאכלנו"] ∧
     (context9ap2.drop 9).take 6 = ["ולא", "יהא", "טפל", "חמור", "מן", "העיקר"] ∧
     (context9ap3.drop 12).take 6 = ["אכילה", "שאין", "אדם", "אוכל", "במקום", "רבו"] ∧
     (words.drop 20).take 4 = ["יהודה", "בן", "בתירא", "אומר"] ∧
     (words.drop 31).take 8 = ["שהכהנים", "נכנסין", "להיכל", "ואוכלין", "בקדשי", "קדשים", "ושירי", "מנחות"]) ∧
    (inside false true e ≠ inside true true e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ServiceAndEatingInsideTheSanctuary
