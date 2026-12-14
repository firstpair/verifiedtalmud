import VerifiedTalmud.Catalog
/-! 42b:7. Under the teaching Rav Yosef proposes as the reason for the change, count completed months, leaving calendar conventions unspecified. For this common three-month period, distinct elapsed times cannot give the same balance unless both have reached the threshold. -/
namespace Talmud.YavneWaitingPeriod
open Catalog

def words : List String := ["אמר", "רבי", "חייא", "בר", "אבא", "חזר", "בו", "רבי", "יוחנן", "אמר", "רב", "יוסף", "אי", "הדר", "ביה", "ממתני'", "דכרמא", "הדר", "ביה", "דתניא", "אמר", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "שמעתי", "מפי", "חכמים", "בכרם", "ביבנה", "כולן", "צריכות", "להמתין", "שלשה", "חדשים"]

def remaining (elapsed : Nat) := 3 - elapsed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 1 = ["חייא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 1 = ["יוסף"]) else
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 22).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 0).take 9 = ["אמר", "רבי", "חייא", "בר", "אבא", "חזר", "בו", "רבי", "יוחנן"] ∧
     (words.drop 34).take 5 = ["כולן", "צריכות", "להמתין", "שלשה", "חדשים"]) ∧
    (remaining a ≤ b ↔ 3 ≤ a+b) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 15).take 4 = ["ממתני'", "דכרמא", "הדר", "ביה"] ∧
     (words.drop 29).take 5 = ["שמעתי", "מפי", "חכמים", "בכרם", "ביבנה"]) ∧
    (remaining a = remaining b ↔ a = b ∨ 3 ≤ a ∧ 3 ≤ b) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

end Talmud.YavneWaitingPeriod
