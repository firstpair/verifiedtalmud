import VerifiedTalmud.Catalog
/-! 127b:18. Rabbi Abba sent them to Rav Yosef bar Ḥama; anyone the model marks as the sender is Rabbi Abba. One says “you stole my slave”, the other “I did not steal it, you sold it to me”; the ruling follows in the next paragraph. The flags mark the two claims. -/
namespace Talmud.RabbiAbbaSendsAboutAStolenSlave
open Catalog

def words : List String := ["שלח", "ליה", "ר'", "אבא", "לרב", "יוסף", "בר", "חמא", "האומר", "לחבירו", "עבדי", "גנבת", "והוא", "אומר", "לא", "גנבתי", "מה", "טיבו", "אצלך", "אתה", "מכרתו", "לי"]

abbrev sender (p : Person) : Bool := decide (p = «rabbi-abba»)
abbrev disputed (claimsStolen claimsSold : Bool) : Bool := claimsStolen && claimsSold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["ר'", "אבא"]) else
  if p = «rav-yosef-b-chama» then decide ((words.drop 4).take 4 = ["לרב", "יוסף", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 0).take 8 = ["שלח", "ליה", "ר'", "אבא", "לרב", "יוסף", "בר", "חמא"]) ∧
    (∀ p : Person, sender p = true → p = «rabbi-abba») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yosef-b-chama» = true ∧
     (words.drop 10).take 6 = ["עבדי", "גנבת", "והוא", "אומר", "לא", "גנבתי"]) ∧
    (disputed true true = true ∧ disputed s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiAbbaSendsAboutAStolenSlave
