import VerifiedTalmud.Catalog
/-! 31b:9–10. The first flag marks a Levite who preceded the priest, the second that he took the tithe from the smoothed pile. Then great teruma is still owed and the tithe remains tevel. Rav Pappa suggested that the Levite is exempt even at the pile, as with stalks; the mishna follows Abaye’s answer that after smoothing the Levite owes great teruma. The flags mark the smoothed pile and the Levite’s precedence. -/
namespace Talmud.LeviteWhoTookFromThePile
open Catalog

def paragraph9 : List String := ["ולא", "במעשר", "ראשון", "שלא", "נטלה", "תרומתו:", "פשיטא", "לא", "צריכא", "שהקדימו", "בכרי", "ונטלה", "ממנו", "תרומת", "מעשר", "ולא", "נטלה", "ממנו", "תרומה", "גדולה"]
def paragraph10 : List String := ["מהו", "דתימא", "כדאמר", "ליה", "רב", "פפא", "לאביי", "קמ\"ל", "כדשני", "ליה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayUse (preceded atPile : Bool) := !(preceded && atPile)
abbrev owesGreatTeruma (afterSmoothing preceded : Bool) := preceded && afterSmoothing

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 22).take 4 = ["כדאמר", "ליה", "רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 24).take 3 = ["רב", "פפא", "לאביי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 9).take 11 = ["שהקדימו", "בכרי", "ונטלה", "ממנו", "תרומת", "מעשר", "ולא", "נטלה", "ממנו", "תרומה", "גדולה"]) ∧
    (mayUse a b = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 22).take 5 = ["כדאמר", "ליה", "רב", "פפא", "לאביי"]) ∧
    (owesGreatTeruma s p = true ↔ s = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.LeviteWhoTookFromThePile
