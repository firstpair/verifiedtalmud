import VerifiedTalmud.Catalog

/-!
# Nineveh in Sanhedrin 89b:3–5, Taanit 16a:10–13 and Jerusalem Taanit 2:1:13

The two possible meanings of נהפכת are interpretations of one message.
The two accounts of restitution give different examples. Keep their
explicit claims separate from stronger readings of those examples.
-/
namespace Talmud.Nineveh
open Catalog

inductive Outcome | reform | ruin | unchanged deriving DecidableEq
open Outcome

def fits (messenger : Person) (result : Outcome) :=
  messenger = jonah ∧ (result = reform ∨ result = ruin)

theorem ambiguous_message :
    fits jonah reform ∧ fits jonah ruin ∧ ¬ fits jonah unchanged := by
  simp [fits]

theorem spared (r : Outcome) (h : fits jonah r) : r ≠ ruin ↔ r = reform := by
  rcases h.2 with rfl | rfl <;> simp

theorem prediction_limit (prediction : Person → Outcome) :
    ∃ r, fits jonah r ∧ prediction jonah ≠ r := by
  by_cases h : prediction jonah = reform
  · exact ⟨ruin,ambiguous_message.2.1,by simp [h]⟩
  · exact ⟨reform,ambiguous_message.1,h⟩

/-- The broadcast premise in the reply to the objection about revocation.
    No claim is made that the observers know which meaning will apply. -/
structure Report where
  recipient : Person
  original : Bool
  revoked : Bool
  told : Person → Prop
  witness : Person → Prop
  broadcast : revoked = true → ∀ p, witness p → told p

theorem no_revocation (r : Report) (p : Person) (w : r.witness p) (n : ¬r.told p) :
    r.revoked = false := by
  cases h : r.revoked
  · rfl
  · exact False.elim (n (r.broadcast h p w))

theorem unchanged_instruction (r : Report) (p : Person) (w : r.witness p) (n : ¬r.told p)
    (h : r.recipient = jonah) (o : r.original = true) :
    r.original = true ∧ r.revoked = false ∧ fits r.recipient reform :=
  ⟨o,no_revocation r p w n,h.symm ▸ ambiguous_message.1⟩

inductive Location | held | chest | trunk | cupboard | structureBeam deriving DecidableEq
open Location
abbrev Returns := Location → Bool

/-- Compare the content of the examples under a common reading
    as actual returns. If the beam is a demand, use Compliance below. -/
def account (teacher : Person) (r : Returns) :=
  (teacher = «rabbi-yochanan-b-napacha» ∧
    r held = true ∧ r chest = false ∧ r trunk = false ∧ r cupboard = false) ∨
  (teacher = «shmuel-(amora)» ∧ r structureBeam = true)

def goods (beam : Bool) : Returns
  | held => true
  | structureBeam => beam
  | _ => false

theorem specified_returns (r : Returns) :
    account «rabbi-yochanan-b-napacha» r ↔ ∃ b, r = goods b := by
  simp only [account,eq_self,true_and,false_and,or_false,show «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» by decide]
  constructor
  · rintro ⟨h,c,t,u⟩
    refine ⟨r structureBeam,?_⟩
    funext i
    cases i <;> simp [goods,h,c,t,u]
  · rintro ⟨b,rfl⟩
    simp [goods]

theorem common_model (r : Returns) :
    (account «rabbi-yochanan-b-napacha» r ∧ account «shmuel-(amora)» r) ↔
      r = goods true := by
  rw [specified_returns]
  constructor
  · rintro ⟨⟨b,rfl⟩,h⟩
    simp [account,goods,show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide] at h
    rw [h]
  · rintro rfl
    exact ⟨⟨true,rfl⟩,.inr ⟨rfl,rfl⟩⟩

theorem storage_does_not_settle_beam :
    ∃ r, account «rabbi-yochanan-b-napacha» r ∧ ¬ account «shmuel-(amora)» r := by
  refine ⟨goods false,(specified_returns _).mpr ⟨false,rfl⟩,?_⟩
  simp [account,goods,show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide]

/-- A stronger inference: if even the embedded beam is returned, all
    the other goods must be returned. This is an extra premise. -/
def extendsBeam (r : Returns) := r structureBeam = true → ∀ place, r place = true

theorem conflict_under_extension (r : Returns) (h : extendsBeam r)
    (b : account «shmuel-(amora)» r) : ¬ account «rabbi-yochanan-b-napacha» r := by
  intro y
  have e := (common_model r).mp ⟨y,b⟩
  subst r
  have k := h rfl chest
  contradiction

theorem beam_alone_insufficient :
    ∃ r, account «shmuel-(amora)» r ∧ ¬ extendsBeam r := by
  refine ⟨goods true, .inr ⟨rfl,rfl⟩, ?_⟩
  intro h
  have k := h rfl cupboard
  contradiction
/-- A proclamation and a report of actual conduct have different force. -/
def Compliance (required actual : Returns) :=
  ∀ i, required i = true → actual i = true

theorem requirement_vs_action (actual : Returns)
    (h : account «rabbi-yochanan-b-napacha» actual) :
    ∃ required, account «shmuel-(amora)» required ∧ extendsBeam required ∧
      ¬ Compliance required actual := by
  refine ⟨fun _ => true,.inr ⟨rfl,rfl⟩,fun _ _ => rfl,?_⟩
  obtain ⟨b,rfl⟩ := (specified_returns _).mp h
  intro c
  have k := c chest rfl
  contradiction

theorem strict_hand_reading (r : Returns)
    (strict : ∀ i, r i = true → i = held) :
    ¬ account «shmuel-(amora)» r := by
  intro h
  have beam : r structureBeam = true := by
    simpa [account,show «shmuel-(amora)» ≠ «rabbi-yochanan-b-napacha» by decide] using h
  have k := strict _ beam
  contradiction
end Talmud.Nineveh
