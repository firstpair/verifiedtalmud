import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:1. A finite relation on the three examples in the prayer alone. “Circle” denotes the association in this sentence without assigning a formal office. -/
namespace Talmud.PrayerAssociations
open Catalog

def examples : List String := ["אין", "פרץ", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "דוד", "שיצא", "ממנו", "אחיתופל", "ואין", "יוצאת", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "שאול", "שיצא", "ממנו", "דואג", "האדומי", "ואין", "צוחה", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "אלישע", "שיצא", "ממנו", "גחזי"]

def circle (leader member : Person) :=
  (leader = «king-david» ∧ member = «achitofel») ∨ (leader = «king-saul» ∧ member = «doeg») ∨
  (leader = «elisha» ∧ member = «gechazi»)

def attribution1 : List String := ["אין", "פרץ", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "דוד", "שיצא", "ממנו", "אחיתופל", "ואין", "יוצאת", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "שאול", "שיצא", "ממנו", "דואג", "האדומי", "ואין", "צוחה", "שלא", "תהא", "סיעתנו", "כסיעתו", "של", "אלישע", "שיצא", "ממנו", "גחזי", "ברחובותינו", "שלא", "יהא", "לנו", "בן", "או", "תלמיד", "שמקדיח", "תבשילו", "ברבים:", "(ישעיהו", "מו,", "יב)"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((attribution1.drop 7).take 1 = ["דוד"]) else
  if p = «achitofel» then decide ((attribution1.drop 10).take 1 = ["אחיתופל"]) else
  if p = «king-saul» then decide ((attribution1.drop 18).take 1 = ["שאול"]) else
  if p = «doeg» then decide ((attribution1.drop 21).take 1 = ["דואג"]) else
  if p = «elisha» then decide ((attribution1.drop 30).take 1 = ["אלישע"]) else
  if p = «gechazi» then decide ((attribution1.drop 33).take 1 = ["גחזי"]) else
  false

theorem david (p : Person) : (participant «king-david» = true ∧
     participant «achitofel» = true ∧
     participant «king-saul» = true ∧
     participant «doeg» = true ∧
     participant «elisha» = true ∧
     participant «gechazi» = true ∧
     circle «king-david» «achitofel» ∧ circle «king-saul» «doeg» ∧ circle «elisha» «gechazi») ∧
    (circle p «achitofel» ↔ p = «king-david») := by
  refine ⟨by unfold circle; decide, ?_⟩
  simp [circle,show «achitofel» ≠ «doeg» by decide,show «achitofel» ≠ «gechazi» by decide]

theorem saul (p : Person) : (participant «king-david» = true ∧
     participant «achitofel» = true ∧
     participant «king-saul» = true ∧
     participant «doeg» = true ∧
     participant «elisha» = true ∧
     participant «gechazi» = true ∧
     circle «king-david» «achitofel» ∧ circle «king-saul» «doeg» ∧ circle «elisha» «gechazi») ∧
    (circle «king-saul» p ↔ p = «doeg») := by
  refine ⟨by unfold circle; decide, ?_⟩
  simp [circle,show «king-saul» ≠ «king-david» by decide,show «king-saul» ≠ «elisha» by decide]

theorem determined (x y p : Person) (a : circle x p) (b : circle y p) : (participant «king-david» = true ∧
     participant «achitofel» = true ∧
     participant «king-saul» = true ∧
     participant «doeg» = true ∧
     participant «elisha» = true ∧
     participant «gechazi» = true ∧
     circle «king-david» «achitofel» ∧ circle «king-saul» «doeg» ∧ circle «elisha» «gechazi») ∧
    (x = y) := by
  refine ⟨by unfold circle; decide, ?_⟩
  have d : [«achitofel»,«doeg»,«gechazi»].Nodup := by decide
  simp at d
  unfold circle at *
  grind

theorem remaining (x y : Person) (h : circle x y) (a : x ≠ «king-david») (b : x ≠ «king-saul») :
    (participant «king-david» = true ∧
     participant «achitofel» = true ∧
     participant «king-saul» = true ∧
     participant «doeg» = true ∧
     participant «elisha» = true ∧
     participant «gechazi» = true ∧
     circle «king-david» «achitofel» ∧ circle «king-saul» «doeg» ∧ circle «elisha» «gechazi») ∧
    (x = «elisha» ∧ y = «gechazi») := by
  refine ⟨by unfold circle; decide, ?_⟩
  unfold circle at h
  grind

end Talmud.PrayerAssociations
