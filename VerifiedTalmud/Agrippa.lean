import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# What can be inferred from the accounts of King Agrippa?

SOURCE: Pesachim 64b:9–11. One tally per offering, sixty myriads
of pairs, more than ten registered for each. The final explanation
uses substitute counters. Impurity and distance limit the census.

MODELING: Count registrations. Distinct participants require a separate
no-overlap assumption. Treat the reported number literally only inside
this conditional calculation. There is no historical population claim.

SOURCE: Sotah 41a:17, 41b:3 and Jerusalem Talmud Sotah 7:7:1–2.
The Bavli applies a distinction used by Rav Hisda elsewhere. The
Yerushalmi offers leaning against a wall and reads David's verse
through concentration in prayer.

DISPUTE: Rabbi Hiyya allows an exception for Davidic kings. Rabbi
Ammi reports in the name of Rabbi Shimon ben Lakish that even these
kings may not sit in the restricted courtyard.

MODELING: Check consistency with this restriction alone. Leave dynastic
status explicit. No claim identifying a particular historical Agrippa.
-/

namespace Talmud.Agrippa
open Catalog

/-- One new counted offering adds its entire registration group. -/
inductive Tally : Nat → Nat → Prop
  | empty : Tally 0 0
  | add {n total size : Nat} : Tally n total → 10 < size →
      Tally (n + 1) (total + size)

def attribution9 : List String := ["תנו", "רבנן", "פעם", "אחת", "ביקש", "אגריפס", "המלך", "ליתן", "עיניו", "באוכלוסי", "ישראל", "אמר", "ליה", "לכהן", "גדול", "תן", "עיניך", "בפסחים", "נטל", "כוליא", "מכל", "אחד", "ונמצאו", "שם", "ששים", "ריבוא", "זוגי", "כליות", "כפלים", "כיוצאי", "מצרים", "חוץ", "מטמא", "ושהיה", "בדרך", "רחוקה", "ואין", "לך", "כל", "פסח", "ופסח", "שלא", "נמנו", "עליו", "יותר", "מעשרה", "בני", "אדם", "והיו", "קוראין", "אותו", "פסח", "מעובין"]

def participant (p : Person) : Bool :=
  if p = «agrippa» then decide ((attribution9.drop 5).take 1 = ["אגריפס"]) else
  false

theorem minimum (n total : Nat) (h : Tally n total) : (participant «agrippa» = true) ∧
    (11 * n ≤ total) := by
  refine ⟨by decide, ?_⟩
  induction h <;> omega

theorem sharp (n extra : Nat) : (participant «agrippa» = true) ∧
    (Tally (n + 1) (11 * (n + 1) + extra)) := by
  refine ⟨by decide, ?_⟩
  induction n with
  | zero =>
    have h := Tally.add (size := 11 + extra) .empty (by omega)
    simpa using h
  | succ n ih =>
    have h := Tally.add (size := 11) ih (by omega)
    rw [show 11 * (n + 1 + 1) + extra = 11 * (n + 1) + extra + 11 by omega]
    exact h

def requestedCount (king : Person) (total : Nat) : Prop :=
  king = agrippa ∧ Tally (2 * 600000) total

theorem possible_totals (total : Nat) :
    requestedCount agrippa total ↔ 13200000 ≤ total := by
  constructor
  · intro h
    exact (minimum _ _ h.2).2
  · intro h
    have t := (sharp 1199999 (total - 13200000)).2
    rw [show 11 * (1199999 + 1) + (total - 13200000) = total by omega] at t
    exact ⟨rfl, t⟩

theorem missing_people (total omitted : Nat) (h : requestedCount agrippa total)
    (positive : 0 < omitted) : 13200000 < total + omitted := by
  have := (possible_totals total).mp h
  omega

/-- Even an exact count of registrations cannot fix the total number
of people if the number omitted is unknown, assuming no overlap. -/
theorem no_population_ceiling (total cap : Nat) (h : requestedCount agrippa total) :
    ∃ omitted : Nat, 0 < omitted ∧ cap < total + omitted ∧ 13200000 < total + omitted := by
  exact ⟨cap + 1, by omega, by omega, missing_people _ _ h (by omega)⟩

def consistent (authority king : Person) (dynasty : Person → Prop)
    (restricted seated : Prop) : Prop :=
  restricted → seated → authority = «rabbi-chiyya» ∧ dynasty king

theorem disagreement (king : Person) (d : Person → Prop) (r s : Prop) :
    (consistent «rabbi-chiyya» king d r s ∧
      ¬ consistent «rabbi-shimon-b-lakish» king d r s) ↔ r ∧ s ∧ d king := by
  simp [consistent, «rabbi-chiyya», «rabbi-shimon-b-lakish»]
  grind

theorem two_resolutions (d : Person → Prop) (hd : ¬ d agrippa) (r s : Prop) :
    (consistent «rabbi-chiyya» agrippa d r s ∧
     consistent «rabbi-shimon-b-lakish» agrippa d r s) ↔ ¬ r ∨ ¬ s := by
  simp [consistent, hd]
  grind

theorem literal_seat (d : Person → Prop) (hd : ¬ d agrippa) (r : Prop) :
    consistent «rabbi-chiyya» agrippa d r True ↔ ¬ r := by
  simp [consistent, hd]

theorem david_contrast (d : Person → Prop) (hd : d «king-david») (s : Prop) :
    (consistent «rabbi-chiyya» «king-david» d True s ∧
     ¬ consistent «rabbi-shimon-b-lakish» «king-david» d True s) ↔ s := by
  rw [disagreement]
  simp [hd]

/-- Does the cited verse by itself establish a literal seated posture?
Keep the evidentiary question separate from the actual posture. -/
def verseEvidence (reader king : Person) (literal : Prop) : Prop :=
  king = «king-david» ∧ (reader = «rebbi-ayvu-b-naggari» → ¬ literal)

theorem verse_not_counterexample (d : Person → Prop) (r s : Prop)
    (e : verseEvidence «rebbi-ayvu-b-naggari» «king-david» s) :
    consistent «rabbi-shimon-b-lakish» «king-david» d r s ∧
    consistent «rabbi-chiyya» «king-david» d r s := by
  have hs := e.2 rfl
  simp [consistent, hs]

end Talmud.Agrippa
