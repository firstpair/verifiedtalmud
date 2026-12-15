import VerifiedTalmud.Catalog
/-! 38a:2. Assume the traveler now has a lulav. Represent afternoon by an instant after the morning boundary but before day’s end. Use discrete slots numbered from the start of the day and an exclusive closing endpoint. No specific hour is assumed. -/
namespace Talmud.TheTravelersLulavAtTheTable
open Catalog

def words : List String := ["מתני׳", "מי", "שבא", "בדרך", "ולא", "היה", "בידו", "לולב", "ליטול", "לכשיכנס", "לביתו", "יטול", "על", "שלחנו", "לא", "נטל", "שחרית", "יטול", "בין", "הערבים", "שכל", "היום", "כשר", "ללולב:"]

abbrev opportunity (taken : Bool) (now close : Nat) := taken = false ∧ now < close

theorem textualCase (m t e : Nat) :
    ((words.drop 9).take 5 = ["לכשיכנס", "לביתו", "יטול", "על", "שלחנו"] ∧
     (words.drop 14).take 6 = ["לא", "נטל", "שחרית", "יטול", "בין", "הערבים"]) ∧
    (m ≤ t → t < e → opportunity false t e) := by
  refine ⟨by decide, ?_⟩
  simp [opportunity]

theorem consequence (t e : Nat) :
    ((words.drop 20).take 4 = ["שכל", "היום", "כשר", "ללולב:"]) ∧
    (opportunity false t e ↔ 0 < e - t) := by
  refine ⟨by decide, ?_⟩
  simp [opportunity]
  <;> omega

end Talmud.TheTravelersLulavAtTheTable
