import VerifiedTalmud.Catalog
/-! 17b:1. A finite relation on the three examples in the prayer alone. “Circle” denotes the association in this sentence without assigning a formal office. -/
namespace Talmud.PrayerAssociations
open Catalog

def examples : List String := ["אין", "פרץ", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "דוד", "שיצא", "ממנו", "אחיתופל", "ואין", "יוצאת", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "שאול", "שיצא", "ממנו", "דואג", "האדומי", "ואין", "צוחה", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "אלישע", "שיצא", "ממנו", "גחזי"]

def circle (leader member : Person) :=
  (leader = «king-david» ∧ member = «achitofel») ∨ (leader = «king-saul» ∧ member = «doeg») ∨
  (leader = «elisha» ∧ member = «gechazi»)

theorem david (p : Person) : circle p «achitofel» ↔ p = «king-david» := by
  simp [circle,show «achitofel» ≠ «doeg» by decide,show «achitofel» ≠ «gechazi» by decide]

theorem saul (p : Person) : circle «king-saul» p ↔ p = «doeg» := by
  simp [circle,show «king-saul» ≠ «king-david» by decide,show «king-saul» ≠ «elisha» by decide]

theorem determined (x y p : Person) (a : circle x p) (b : circle y p) : x = y := by
  have d : [«achitofel»,«doeg»,«gechazi»].Nodup := by decide
  simp at d
  unfold circle at *
  grind

theorem remaining (x y : Person) (h : circle x y) (a : x ≠ «king-david») (b : x ≠ «king-saul») :
    x = «elisha» ∧ y = «gechazi» := by
  unfold circle at h
  grind

end Talmud.PrayerAssociations
