import VerifiedTalmud.Catalog
import VerifiedTalmud.PurchasedFieldReading
/-! 26b:5. The question about Rabbi Yehuda and Rabbi Shimon introduces a field later consecrated by a priest. Its final twelve words are identical to the distinction in Arakhin 26a. Only the ancestral reading carries the negation. Matching the text of this reply against the earlier alternatives determines whether the proposed redemption would restore ancestral status or merely convey purchased status. -/
namespace Talmud.ThePriestsRededicatedField
open Catalog

def words : List String := ["ותסברא", "רבי", "יהודה", "ורבי", "שמעון", "האי", "עוד", "מאי", "דרשי", "ביה", "אלא", "הכא", "במאי", "עסקינן", "בשדה", "שיצאה", "לכהנים", "והקדישה", "כהן", "ואתו", "בעלים", "למיפרקה", "ס\"ד", "אמינא", "לא", "תיפרוק", "שתהא", "כשדה", "מקנה", "ת\"ל", "עוד", "לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]

def localReading (original : Bool) :=
  if original then (words.drop 33).take 2 else (words.drop 36).take 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 2 = ["ורבי", "שמעון"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["בשדה", "שיצאה", "לכהנים", "והקדישה", "כהן"] ∧
     (words.drop 31).take 6 = ["לכמות", "שהיתה", "אינה", "נגאלת", "אבל", "נגאלת"]) ∧
    ((words.drop 29).take 12 = (PurchasedFieldReading.words.drop 23).take 12 ∧ ("אינה" ∈ localReading x ↔ x = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (x y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 33).take 8 = ["אינה", "נגאלת", "אבל", "נגאלת", "שתהא", "לפניו", "כשדה", "מקנה"]) ∧
    (localReading x = localReading y ↔ x = y) := by
  refine ⟨by decide, ?_⟩
  have inj : ∀ b, "אינה" ∈ localReading b ↔ b = true := fun b => (textualCase b).2.2
  constructor
  · intro h
    have t := inj x
    rw [h,inj y] at t
    cases x <;> cases y <;> simp_all
  · intro h; rw [h]

end Talmud.ThePriestsRededicatedField
