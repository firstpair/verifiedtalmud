import VerifiedTalmud.Catalog
/-! 107a:1, 107a:4, 107a:5. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan requiring admission and denial for a deposit. Rabbi Ḥiyya bar Yosef assigns this clause to loans. Compare the gate alone for a complete denial. Record the proposed reluctance to deny everything in a benefactor’s presence. For this explanation alone, the presence of a depositor lacks that specific effect. Rami bar Ḥama applies the requirement to the unpaid keeper, borrower, paid keeper and renter. With whole units, a positive admission and positive remainder require at least two. -/
namespace Talmud.TheLoanAndTheFourKeepers
open Catalog

def paragraph1 : List String := ["עירוב", "פרשיות", "כתוב", "כאן", "וכי", "כתיב", "(שמות", "כב,", "ח)", "כי", "הוא", "זה", "אמלוה", "הוא", "דכתיב", "ומאי", "שנא", "מלוה"]
def paragraph4 : List String := ["וגבי", "מלוה", "הוא", "דאיכא", "למימר", "הכי", "אבל", "גבי", "פקדון", "מעיז", "ומעיז"]
def paragraph5 : List String := ["תני", "רמי", "בר", "חמא", "ארבעה", "שומרין"]
def context106bp21 : List String := ["ואמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הטוען", "טענת", "גנב", "בפקדון", "אינו", "חייב", "עד", "שיכפור", "במקצת", "ויודה", "במקצת", "מאי", "טעמא", "דאמר", "קרא", "(שמות", "כב,", "ח)", "כי", "הוא", "זה", "ופליגא", "דר'", "חייא", "בר", "יוסף", "דאמר", "ר'", "חייא", "בר", "יוסף"]
def context107ap2 : List String := ["כדרבה", "דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "במקצת", "הטענה", "ישבע", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו", "והאי", "בכולי", "בעי", "דנכפריה", "והאי", "דלא", "כפריה", "משום", "דאין", "אדם", "מעיז", "פניו"]
def context107bp1 : List String := ["צריכין", "כפירה", "במקצת", "והודאה", "במקצת", "ואלו", "הן", "שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5

inductive Keeper where
  | unpaid | borrower | paid | renter
  deriving DecidableEq
def meets (loanOnly isLoan : Bool) (demand conceded : Nat) :=
  (loanOnly = true ∧ isLoan = false) ∨ (0 < conceded ∧ conceded < demand)
def oathGate (_keeper : Keeper) := meets false false
def hesitation (loan facesCreditor : Bool) := loan && facesCreditor

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((context106bp21.drop 1).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context106bp21.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-hiyya-b-yosef» then decide ((context106bp21.drop 33).take 5 = ["דאמר", "ר'", "חייא", "בר", "יוסף"]) else
  if p = «rabbah-b-nachmani» then decide ((context107ap2.drop 1).take 2 = ["דאמר", "רבה"]) else
  if p = «rami-b-hama» then decide ((words.drop 29).take 4 = ["תני", "רמי", "בר", "חמא"]) else
  false

theorem allocation (claim : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hiyya-b-yosef» = true ∧
     (words.drop 0).take 4 = ["עירוב", "פרשיות", "כתוב", "כאן"] ∧
     (words.drop 9).take 6 = ["כי", "הוא", "זה", "אמלוה", "הוא", "דכתיב"]) ∧
    (meets true false claim 0 ∧ ¬ meets false false claim 0 ∧ ¬ meets true true claim 0) := by
  refine ⟨by decide, ?_⟩
  simp [meets]

theorem explanation (present : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 11 = ["וגבי", "מלוה", "הוא", "דאיכא", "למימר", "הכי", "אבל", "גבי", "פקדון", "מעיז", "ומעיז"]) ∧
    (hesitation true present ≠ hesitation false present ↔ present = true) := by
  refine ⟨by decide, ?_⟩
  cases present <;> decide

theorem four (k : Keeper) (claim : Nat) :
    (inPassage «rami-b-hama» = true ∧
     (context107bp1.drop 0).take 5 = ["צריכין", "כפירה", "במקצת", "והודאה", "במקצת"] ∧
     (context107bp1.drop 7).take 6 = ["שומר", "חנם", "והשואל", "נושא", "שכר", "והשוכר"] ∧
     (words.drop 29).take 6 = ["תני", "רמי", "בר", "חמא", "ארבעה", "שומרין"]) ∧
    ((∃ c, oathGate k claim c) ↔ 2 ≤ claim) := by
  refine ⟨by decide, ?_⟩
  simp [oathGate, meets]
  constructor
  · rintro ⟨c, hc, hd⟩
    omega
  · intro h
    exact ⟨1, by omega, by omega⟩

end Talmud.TheLoanAndTheFourKeepers
