import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Taanit. Ending a rain fast and responding to local distress

SOURCE: Bavli 19a:1,10–11 and 25b:10–12, Jerusalem Talmud 3:3, 3:4
and 3:11. The community is already fasting for rain and enough has
fallen to trigger the timing question. The local distress cases concern
ordinary days. Other causes for a fast are outside this model.
MODELING: Measured from sunrise in integer ticks. A seasonal hour h is
positive and the day spans 12h. Negative times represent earlier rain.
The text says before and after. Keep the exact instant open.
-/

namespace Talmud.Taanit
open Catalog

inductive Verdict where
  | stop | finish | unstated
  deriving DecidableEq
open Verdict

def result (cut t : Int) : Verdict :=
  if t < cut then stop else if cut < t then finish else unstated

theorem exact_instant (cut t : Int) :
    result cut t = unstated ↔ t = cut := by
  unfold result
  grind

theorem strict_difference (a b t : Int) :
    (result a t = finish ∧ result b t = stop) ↔ a < t ∧ t < b := by
  unfold result
  grind

/-- Three positions in the baraita on 25b. This identifies the rules
only within that report. The Mishnah names Eliezer for noon. -/
def baraita (speaker : Person) (h cut : Int) : Prop :=
  (speaker = Person.meir ∧ cut = 0) ∨
  (speaker = Person.yehuda ∧ cut = 6*h) ∨
  (speaker = «rabbi-yose-b-chalafta» ∧ cut = 9*h)

private theorem thresholds (h a b c : Int)
    (ha : baraita Person.meir h a) (hb : baraita Person.yehuda h b)
    (hc : baraita «rabbi-yose-b-chalafta» h c) :
    a = 0 ∧ b = 6*h ∧ c = 9*h := by
  unfold baraita at *
  constructor
  · rcases ha with ⟨_, e⟩ | ⟨bad, _⟩ | ⟨bad, _⟩ <;> first | assumption | contradiction
  constructor
  · rcases hb with ⟨bad, _⟩ | ⟨_, e⟩ | ⟨bad, _⟩ <;> first | assumption | contradiction
  · rcases hc with ⟨bad, _⟩ | ⟨bad, _⟩ | ⟨_, e⟩ <;> first | assumption | contradiction

theorem unanimity (h t a b c : Int) (pos : 0 < h)
    (ha : baraita Person.meir h a) (hb : baraita Person.yehuda h b)
    (hc : baraita «rabbi-yose-b-chalafta» h c) :
    (result a t = result b t ∧ result b t = result c t) ↔ t < 0 ∨ 9*h < t := by
  obtain ⟨rfl,rfl,rfl⟩ := thresholds h a b c ha hb hc
  unfold result
  grind

theorem middle_intervals (h t a b c : Int) (pos : 0 < h)
    (ha : baraita Person.meir h a) (hb : baraita Person.yehuda h b)
    (hc : baraita «rabbi-yose-b-chalafta» h c) :
    ((result a t = finish ∧ result b t = stop ∧ result c t = stop) ↔
      0 < t ∧ t < 6*h) ∧
    ((result a t = finish ∧ result b t = finish ∧ result c t = stop) ↔
      6*h < t ∧ t < 9*h) := by
  obtain ⟨rfl,rfl,rfl⟩ := thresholds h a b c ha hb hc
  unfold result
  grind

def precedent (speaker subject : Person) (h cut : Int) : Prop :=
  speaker = «rabbi-yose-b-chalafta» ∧ subject = ahab ∧ cut = 9*h

def attribution11 : List String := ["רבי", "יוסי", "אומר", "קודם", "ט'", "שעות", "לא", "ישלימו", "לאחר", "ט'", "שעות", "ישלימו", "שכן", "מצינו", "באחאב", "מלך", "ישראל", "שהתענה", "מתשע", "שעות", "ולמעלה", "שנאמר", "(מלכים", "א", "כא,", "כט)", "הראית", "כי", "נכנע", "אחאב", "וגו'"]
def attribution12 : List String := ["ר'", "יהודה", "נשיאה", "גזר", "תעניתא", "וירדו", "להם", "גשמים", "לאחר", "הנץ", "החמה", "סבר", "לאשלומינהו", "א\"ל", "רבי", "אמי", "קודם", "חצות", "ואחר", "חצות", "שנינו", "שמואל", "הקטן", "גזר", "תעניתא", "וירדו", "להם", "גשמים", "קודם", "הנץ", "החמה", "כסבורין", "העם", "לומר", "שבחו", "של", "צבור", "הוא"]

def participant (p : Person) : Bool :=
  if p = «elijah» then decide ((attribution11.drop 26).take 4 = ["הראית", "כי", "נכנע", "אחאב"]) else
  if p = «yehuda-nesia-rain-fast» then decide ((attribution12.drop 1).take 2 = ["יהודה", "נשיאה"]) else
  if p = «shmuel-the-little» then decide ((attribution12.drop 21).take 2 = ["שמואל", "הקטן"]) else
  false

theorem ahab_interval (h cut : Int) (pos : 0 < h)
    (hA : precedent «rabbi-yose-b-chalafta» ahab h cut) :
    (participant «elijah» = true) ∧
    (cut - 6*h = 12*h - cut ∧ 0 < 12*h - cut ∧
    result (6*h) cut = finish ∧ result cut cut = unstated) := by
  refine ⟨by decide, ?_⟩
  rw [hA.2.2, (exact_instant _ _).2 rfl]
  simp [result, show ¬ 9*h < 6*h by omega, show 6*h < 9*h by omega]
  omega

def noon (speaker : Person) (h cut : Int) : Prop :=
  (speaker = Person.eliezer ∨ speaker = «rabbi-ammi») ∧ cut = 6*h

theorem noon_equivalence (h a b t : Int)
    (ha : noon Person.eliezer h a) (hb : noon «rabbi-ammi» h b) :
    (participant «yehuda-nesia-rain-fast» = true ∧
     participant «shmuel-the-little» = true) ∧
    (result a t = result b t ∧ baraita Person.yehuda h a) := by
  refine ⟨by decide, ?_⟩
  rw [ha.2,hb.2]
  exact ⟨rfl, .inr (.inl ⟨rfl,rfl⟩)⟩

/-- The account in Lod reports only that the rain preceded noon. -/
def lod (speaker : Person) (h t : Int) : Prop :=
  speaker = Person.tarfon ∧ t < 6*h

theorem lod_consistency (h t c : Int) (ht : lod Person.tarfon h t)
    (hc : noon Person.eliezer h c) :
    result c t = stop ∧ (result 0 t = finish ↔ 0 < t) := by
  rw [hc.2]
  have := ht.2
  unfold result
  grind

theorem lod_underdetermined (h : Int) (pos : 0 < h) :
    ∃ t u, lod Person.tarfon h t ∧ lod Person.tarfon h u ∧
      result 0 t = stop ∧ result 0 u = finish := by
  refine ⟨-1, 1, ⟨rfl,by omega⟩, ⟨rfl,by omega⟩, rfl, rfl⟩

def majority (speaker : Person) (h t : Int) : Prop :=
  speaker = «rebbi-yose-b-rebbu-abun» ∧ 12*h - t < t

theorem majority_test (h t c : Int) (hc : noon Person.eliezer h c) :
    result c t = finish ↔ majority «rebbi-yose-b-rebbu-abun» h t := by
  rw [hc.2]
  simp [majority, result]
  grind

/-! ## Towns and their neighbors, 19a:1 and Jerusalem 3:3:6, 3:4:8.
Count communities participating in each action. No assumption about
the population of a town. The anonymous view has no named author. -/

structure Response where
  fast : Bool
  sound : Bool
  deriving DecidableEq

def reply (speaker : Option Person) (affected : Bool) : Response :=
  if affected then ⟨true,true⟩
  else if speaker = some Person.akiva then ⟨false,true⟩ else ⟨true,false⟩

theorem agreement_location (affected : Bool) :
    reply none affected = reply (some Person.akiva) affected ↔ affected = true := by
  cases affected <;> decide

def tally (speaker : Option Person) : List Bool → Nat × Nat
  | [] => (0,0)
  | a :: rest =>
    let r := reply speaker a
    let n := tally speaker rest
    (r.fast.toNat + n.1, r.sound.toNat + n.2)

theorem local_totals (towns : List Bool) :
    tally none towns = (towns.length, towns.count true) ∧
    tally (some Person.akiva) towns = (towns.count true, towns.length) := by
  induction towns with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases a <;> simp [tally, ih.1, ih.2, reply, Nat.add_comm]

theorem swapped (towns : List Bool) :
    (tally none towns).swap = tally (some Person.akiva) towns := by
  rw [(local_totals towns).1, (local_totals towns).2]
  rfl

theorem neighbors_only (towns : List Bool) :
    (tally none towns).1 - (tally (some Person.akiva) towns).1 = towns.count false := by
  rw [(local_totals towns).1, (local_totals towns).2]
  have h : towns.length = towns.count true + towns.count false := by
    induction towns with
    | nil => rfl
    | cons a xs ih => cases a <;> simp <;> omega
  simp [h]

end Talmud.Taanit
