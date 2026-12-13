import VerifiedTalmud.Catalog
/-! 8a:3. Rav Ḥiyya bar Ashi reports Rav’s two topic-specific blessings. Exactly one of them applies when the household illness and need for sustenance conditions differ. Counting the general place once in addition to the two topic-specific places gives three possibilities precisely when both needs arise. -/
namespace Talmud.RavPrayerDestinations
open Catalog

def words : List String := ["א\"ר", "חייא", "בר", "אשי", "אמר", "רב", "אע\"פ", "שאמרו", "שואל", "אדם", "צרכיו", "בשומע", "תפלה", "אם", "יש", "לו", "חולה", "בתוך", "ביתו", "אומר", "בברכת", "חולים", "ואם", "צריך", "לפרנסה", "אומר", "בברכת", "השנים"]

def destinations (sick livelihood : Bool) := (if sick then 1 else 0 : Nat) + (if livelihood then 1 else 0 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «rav-chiya-b-ashi» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 15 = ["אם", "יש", "לו", "חולה", "בתוך", "ביתו", "אומר", "בברכת", "חולים", "ואם", "צריך", "לפרנסה", "אומר", "בברכת", "השנים"]) ∧
    (destinations s l = 1 ↔ s ≠ l) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 5 = ["שואל", "אדם", "צרכיו", "בשומע", "תפלה"] ∧
     (words.drop 13).take 15 = ["אם", "יש", "לו", "חולה", "בתוך", "ביתו", "אומר", "בברכת", "חולים", "ואם", "צריך", "לפרנסה", "אומר", "בברכת", "השנים"]) ∧
    (1 + destinations s l = 3 ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.RavPrayerDestinations
