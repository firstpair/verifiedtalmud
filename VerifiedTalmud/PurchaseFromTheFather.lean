import VerifiedTalmud.Catalog
/-! 14a:18. Compare Rabbi Meir’s case of inheritance already realized at dedication with the potential to inherit. The latter interpretation given for Rabbi Yehuda and Rabbi Shimon can include a later death without a general rule based on redemption time. Fix the order in the question. Potential inheritance at dedication includes this field, unlike one with no such connection. -/
namespace Talmud.PurchaseFromTheFather
open Catalog

def words : List String := ["דתניא", "מנין", "ללוקח", "שדה", "מאביו", "והקדישה", "ואח\"כ", "מת", "אביו", "מנין", "שתהא", "לפניו", "כשדה", "אחוזה", "ת\"ל", "(ויקרא", "כז,", "כב)", "אם", "את", "שדה", "מקנתו", "אשר", "לא", "משדה", "אחוזתו"]
def context14ap19 : List String := ["שדה", "שאינה", "ראויה", "להיות", "שדה", "אחוזה", "יצתה", "זו", "שראויה", "להיות", "שדה", "אחוזה", "דברי", "רבי", "יהודה", "ור\"ש"]
def context14ap20 : List String := ["ר'", "מאיר", "אומר", "מנין", "ללוקח", "שדה", "מאביו", "ומת", "אביו", "ואחר", "כך", "הקדישה", "מנין", "שתהא", "לפניו", "כשדה", "אחוזה"]


def ancestral (potential inherited couldInherit : Bool) := inherited || (potential && couldInherit)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context14ap19.drop 15).take 1 = ["ור\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context14ap19.drop 12).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((context14ap20.drop 1).take 2 = ["מאיר", "אומר"]) else
  false

theorem chronology (inherited possible : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context14ap20.drop 7).take 5 = ["ומת", "אביו", "ואחר", "כך", "הקדישה"] ∧
     (words.drop 2).take 7 = ["ללוקח", "שדה", "מאביו", "והקדישה", "ואח\"כ", "מת", "אביו"]) ∧
    (ancestral true inherited possible ≠ ancestral false inherited possible ↔ inherited = false ∧ possible = true) := by
  refine ⟨by decide, ?_⟩
  cases inherited <;> cases possible <;> decide

theorem field :
    (inPassage «shimon-bar-yochai» = true ∧
     (context14ap19.drop 6).take 6 = ["יצתה", "זו", "שראויה", "להיות", "שדה", "אחוזה"] ∧
     (words.drop 9).take 5 = ["מנין", "שתהא", "לפניו", "כשדה", "אחוזה"] ∧
     (words.drop 22).take 4 = ["אשר", "לא", "משדה", "אחוזתו"]) ∧
    (ancestral true false true = true ∧ ancestral true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PurchaseFromTheFather
