import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CheeseDecree
open Catalog
set_option autoImplicit false

/-! The procedural response and a proposed substantive reason
for the decree are separate claims. -/
inductive Report where | newDecree | twelveMonths
def attributed (r : Report) (p : Person) :=
  p = «ulla» ∨ (r = .newDecree ∧ p = «rav-shmuel-b-abba»)

def cite0 : List String := ["מ\"ט", "אמר", "עולא", "ואיתימא", "רב", "שמואל", "בר", "אבא", "גזרה", "חדשה", "היא", "ואין", "מפקפקין", "בה", "מאי", "גזירתא", "אר\"ש", "בן", "פזי", "אמר", "ריב\"ל", "משום", "ניקור"]
def cite1 : List String := ["ולימא", "ליה", "משום", "ניקור", "כדעולא", "דאמר", "עולא", "כי", "גזרי", "גזירתא", "במערבא", "לא", "מגלו", "טעמא", "עד", "תריסר", "ירחי", "שתא", "דלמא", "איכא", "איניש", "דלא", "ס\"ל", "ואתי", "לזלזולי", "בה"]
def cite2 : List String := ["מגדף", "בה", "ר'", "ירמיה", "אלא", "מעתה", "יבשה", "תשתרי", "ישן", "תשתרי", "דא\"ר", "חנינא", "יבש", "מותר", "אין", "מניחו", "ליבש", "ישן", "מותר", "אין", "מניחו", "לישן"]

def participant (p : Person) : Bool :=
  if p = «ulla» then decide ((cite0.drop 1).take 3 = ["אמר", "עולא", "ואיתימא"]) else
  if p = «rav-shmuel-b-abba» then decide ((cite0.drop 4).take 4 = ["רב", "שמואל", "בר", "אבא"]) else
  if p = «rabbi-shimon-b-pazzi» then decide ((cite0.drop 16).take 3 = ["אר\"ש", "בן", "פזי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((cite0.drop 19).take 2 = ["אמר", "ריב\"ל"]) else
  if p = «rabbi-yirmeyah» then decide ((cite2.drop 0).take 4 = ["מגדף", "בה", "ר'", "ירמיה"]) else
  false

private theorem transmission_core (r : Report) :
    (∃ p, attributed r p ∧ p ≠ «ulla») ↔
    attributed r «rav-shmuel-b-abba» := by
  have h : «rav-shmuel-b-abba» ≠ «ulla» := by decide
  constructor
  · rintro ⟨p,d,k⟩
    exact Or.inr ⟨(d.resolve_left k).1,rfl⟩
  · exact fun k => ⟨_,k,h⟩

theorem transmission (r : Report) :
    (participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((∃ p, attributed r p ∧ p ≠ «ulla») ↔
    attributed r «rav-shmuel-b-abba») := by
  refine ⟨by decide, ?_⟩
  have h : «rav-shmuel-b-abba» ≠ «ulla» := by decide
  constructor
  · rintro ⟨p,d,k⟩
    exact Or.inr ⟨(d.resolve_left k).1,rfl⟩
  · exact fun k => ⟨_,k,h⟩

private theorem both_reports_core (p : Person) :
    (∀ r, attributed r p) ↔ p = «ulla» := by
  constructor
  · intro h
    simpa [attributed] using h .twelveMonths
  · exact fun h _ => Or.inl h

theorem both_reports (p : Person) :
    (participant «rav-shmuel-b-abba» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((∀ r, attributed r p) ↔ p = «ulla») := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    simpa [attributed] using h .twelveMonths
  · exact fun h _ => Or.inl h

def waiting (months : Nat) := months < 12

private theorem earliest_core (m : Nat) :
    ¬waiting (m + (12-m)) ∧ ∀ k, ¬waiting (m+k) → 12-m ≤ k := by
  unfold waiting
  constructor
  · omega
  · intro k
    omega

/-- Formalize the ancient premises invoked in the objection_core
without drawing practical food-safety conclusions. -/

theorem earliest (m : Nat) :
    (participant «ulla» = true) ∧
    (¬waiting (m + (12-m)) ∧ ∀ k, ¬waiting (m+k) → 12-m ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold waiting
  constructor
  · omega
  · intro k
    omega

/-- Formalize the ancient premises invoked in the objection_core
without drawing practical food-safety conclusions. -/
def possible (dry aged : Prop) :=
  ∃ concern : Prop, concern ∧ (dry → ¬concern) ∧ (aged → ¬concern)

private theorem objection_core (d a : Prop) : possible d a ↔ ¬(d ∨ a) := by
  constructor
  · rintro ⟨_,c,x,y⟩ (u | v)
    · exact x u c
    · exact y v c
  · intro h
    exact ⟨True,trivial,fun u _ => h (.inl u),fun v _ => h (.inr v)⟩

theorem objection (d a : Prop) : (participant «ulla» = true ∧
     participant «rav-shmuel-b-abba» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (possible d a ↔ ¬(d ∨ a)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨_,c,x,y⟩ (u | v)
    · exact x u c
    · exact y v c
  · intro h
    exact ⟨True,trivial,fun u _ => h (.inl u),fun v _ => h (.inr v)⟩

private theorem independence_core (d a : Prop) (h : d ∨ a) :
    ∃ m n, waiting m ∧ ¬waiting n ∧ ¬possible d a :=
  ⟨0,12,by simp [waiting],by simp [waiting],fun k => (objection_core d a).mp k h⟩

theorem independence (d a : Prop) (h : d ∨ a) :
    (participant «ulla» = true ∧
     participant «rav-shmuel-b-abba» = true ∧
     participant «rabbi-shimon-b-pazzi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-yirmeyah» = true) ∧
    (∃ m n, waiting m ∧ ¬waiting n ∧ ¬possible d a) :=
  ⟨by decide, ⟨0,12,by simp [waiting],by simp [waiting],fun k => (objection_core d a).mp k h⟩⟩

end Talmud.CheeseDecree
