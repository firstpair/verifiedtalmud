import VerifiedTalmud.Catalog

namespace Talmud.WeddingFeast
open Catalog
set_option autoImplicit false

/-! SOURCE: Avodah Zarah 8a:14–18, 8b:1–3. Keep commerce at a
personal celebration separate from invitations to a wedding feast.
MODELING: One wedding, one episode of preparation and one invitation.
These predicates isolate the passage's particular grounds for concern. -/

/-- Rav Ashi's two exclusions. For the proposed wider rule consider
the celebrant and his dependents, with a possible margin of days. -/
def personalTrade (speaker : Person) (distance : Nat) (principal : Bool) : Prop :=
  speaker = «rav-ashi» ∧ distance = 0 ∧ principal = true

theorem wider_trade_cases (distance margin : Nat) (principal : Bool) :
    (distance ≤ margin ∧ ¬ personalTrade «rav-ashi» distance principal) ↔
    (0 < distance ∧ distance ≤ margin) ∨ (distance = 0 ∧ principal = false) := by
  cases principal <;> simp [personalTrade] <;> omega

/-- DISPUTE: the call versus eating the offering (8a:17–18).
The first view starts at the call. The alternative requires actual eating. -/
inductive Reading where
  | call (speaker : Person)
  | eating

def reached (view : Reading) (called ate now : Nat) : Prop :=
  match view with
  | .call p => p = «rava» ∧ called ≤ now
  | .eating => ate ≤ now

theorem call_only_interval (called ate now : Nat) (order : called ≤ ate) :
    (¬ (reached (.call «rava») called ate now ↔ reached .eating called ate now)) ↔
    called ≤ now ∧ now < ate := by
  simp [reached]
  omega

/-- The same objection for a group eating only its own provisions.
Absence of consumption of the offering is an explicit premise. -/
structure Feast where
  attended : Bool
  ownFoodOnly : Bool
  ownDrinkOnly : Bool
  ownAttendant : Bool
  ateOffering : Bool
  consistent : ownFoodOnly = true → ateOffering = false

def ascribed (p : Person) (f : Feast) : Prop :=
  p = «rabbi-yishmael-b-elisha» ∧ f.attended ∧ f.ownFoodOnly ∧ f.ownDrinkOnly ∧ f.ownAttendant

theorem ascription_without_eating :
    (∃ f, ascribed «rabbi-yishmael-b-elisha» f) ∧
    (∀ f, ascribed «rabbi-yishmael-b-elisha» f → f.ateOffering = false) := by
  constructor
  · exact ⟨⟨true,true,true,true,false,fun _ => rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  · intro f h
    exact f.consistent h.2.2.1

/-- SOURCE: Rav Pappa in the name of Rava on the preparatory marker.
Times increase toward the wedding. -/
def preparing (reporter speaker : Person) (barley wedding now : Nat) : Prop :=
  reporter = «rav-pappa» ∧ speaker = «rava» ∧ barley ≤ now ∧ now < wedding

theorem earlier_preparation (first later wedding now : Nat)
    (ordered : first ≤ later ∧ later ≤ wedding) :
    (preparing «rav-pappa» «rava» first wedding now ∧
     ¬ preparing «rav-pappa» «rava» later wedding now) ↔ first ≤ now ∧ now < later := by
  simp [preparing]
  omega

/-- SOURCE: first thirty days (anonymous), then Rav Pappa's limit
for an invitation expressly connected to the wedding. Day one is the first
day after the celebration. The last included day is a calendar parameter. -/
def ordinary (p : Person) (last day : Nat) (explicitLink : Bool) : Prop :=
  p = «rav-pappa» ∧ 1 ≤ day ∧ (day ≤ 30 ∨ (explicitLink ∧ day ≤ last))

theorem when_words_matter (last day : Nat) :
    (¬ (ordinary «rav-pappa» last day true ↔ ordinary «rav-pappa» last day false)) ↔
    30 < day ∧ day ≤ last := by
  simp [ordinary]
  omega

theorem delay_cannot_create_bar (last early late : Nat) (a b : Bool)
    (dates : 1 ≤ early ∧ early ≤ late) (speech : b = true → a = true)
    (h : ordinary «rav-pappa» last late b) : ordinary «rav-pappa» last early a := by
  cases a <;> cases b <;> simp [ordinary] at * <;> omega

theorem recover_limit (last other : Nat) (ends : 30 ≤ last ∧ 30 ≤ other) :
    (∀ d, ordinary «rav-pappa» last d true ↔ ordinary «rav-pappa» other d true) ↔
    last = other := by
  constructor
  · intro same
    have x := same last
    have y := same other
    simp [ordinary] at x y
    omega
  · intro h
    rw [h]
    exact fun _ => Iff.rfl

/-- SOURCE: 8b:3 records a prominent visitor who heard thanksgiving
and withdrew. The text gives no exact day or words of invitation. -/
structure Visit where
  guest : Person
  day : Nat
  prominent : Bool
  heardThanks : Bool

def episode (who : Person) (last : Nat) (v : Visit) : Prop :=
  who = «rav-yitzhak-b-rav-mesharshiyya» ∧ v.guest = who ∧ last < v.day ∧
    v.prominent ∧ v.heardThanks

theorem withdrawal_beyond_ordinary (last : Nat) (ends : 30 ≤ last) (v : Visit)
    (h : episode «rav-yitzhak-b-rav-mesharshiyya» last v) (words : Bool) :
    ¬ ordinary «rav-pappa» last v.day words := by
  obtain ⟨_,_,late,_⟩ := h
  simp [ordinary]
  omega

/-- MODELING: two possible extensions to withdrawal behavior. Neither
is ascribed to a speaker. Both preserve the ordinary rule for other guests. -/
def withdraw (p : Person) (last : Nat) (words requireThanks : Bool) (v : Visit) : Prop :=
  ordinary p last v.day words ∨
  (last < v.day ∧ v.prominent ∧ (requireThanks = true → v.heardThanks = true))

theorem two_extensions (last : Nat) (words : Bool) :
    (∀ v, episode «rav-yitzhak-b-rav-mesharshiyya» last v →
      ∀ need, withdraw «rav-pappa» last words need v) ∧
    (∀ v, v.prominent = false → ∀ need,
      withdraw «rav-pappa» last words need v ↔ ordinary «rav-pappa» last v.day words) := by
  constructor
  · rintro v ⟨_,_,late,prominent,heard⟩ need
    exact Or.inr ⟨late,prominent,fun _ => heard⟩
  · intro v hv need
    simp [withdraw,hv]

theorem extensions_diverge (last : Nat) (ends : 30 ≤ last) (words : Bool) (v : Visit) :
    (withdraw «rav-pappa» last words false v ∧ ¬ withdraw «rav-pappa» last words true v) ↔
    last < v.day ∧ v.prominent = true ∧ v.heardThanks = false := by
  cases v with
  | mk guest day prominent heard =>
    cases words <;> cases prominent <;> cases heard <;> simp [withdraw,ordinary] <;> omega

end Talmud.WeddingFeast
