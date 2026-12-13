import VerifiedTalmud.Catalog

namespace Talmud.Delegation
open Catalog

/- SOURCE: Meilah 20a:12–13, 20b:1–5. The observation is that
an agent who substitutes liver for meat without consultation
has departed from the instructions. Two explanations of the
observation differ over what it implies about categories. -/
def explains (reader : Person) (sameCategory consulted : Bool) :=
  (reader = «rav-chisda» ∧ sameCategory = false) ∨
  (reader = abaye ∧ consulted = false)

def includes (teacher : Person) (ask : Bool) :=
  teacher = Person.akiva ∧ ask = true

theorem consultation (sameCategory : Bool) :
    (explains abaye sameCategory false ∧ ¬ explains «rav-chisda» sameCategory false) ↔
      sameCategory = true := by
  cases sameCategory <;> unfold explains <;> decide

theorem compatible :
    ∃ f : Bool → Bool, (∀ a, f a = true ↔ includes Person.akiva a) ∧
      explains abaye (f true) false ∧ ¬ explains «rav-chisda» (f true) false := by
  exact ⟨id,fun _ => by simp [includes],(consultation true).mpr rfl⟩

/- 20b:4. The Hebrew explicitly names heart only on the first
list. Keep the second list's answer open despite its inclusion
in the English expansion. These are vow exemptions. -/
inductive Item where | liver | poultry | fish | locust | heart
  deriving DecidableEq
open Item

def exempt (speaker : Option Person) (u : Bool) (i : Item) :=
  i = fish ∨ i = locust ∨
  (speaker = some «rabban-shimon-b-gamliel-(ii)» ∧
    (i = liver ∨ i = poultry ∨ (i = heart ∧ u = true)))

theorem stable_difference (i : Item) :
    (∀ u, exempt (some «rabban-shimon-b-gamliel-(ii)») u i ∧ ¬ exempt none u i) ↔
    i = liver ∨ i = poultry := by
  constructor
  · intro h
    have k := h false
    cases i <;> simp_all [exempt]
  · rintro (rfl|rfl) u <;> simp [exempt]

theorem missing_item (i : Item) :
    (exempt (some «rabban-shimon-b-gamliel-(ii)») true i ∧
      ¬ exempt (some «rabban-shimon-b-gamliel-(ii)») false i) ↔ i = heart := by
  cases i <;> simp [exempt]

/- 20a:13, 20b:10–11, 21a:1. Model an explicitly separated
addition. Extend the one/two/three example to ordered portions.
The Boolean parameter leaves an unmarked addition open. -/
inductive Party where | owner | agent | guest | merchant
  deriving DecidableEq
open Party

def charge (reader : Person) (unmarked marked : Bool) (ordered allocated i : Nat) :=
  if allocated < i then guest
  else if reader = «rav-sheshet» ∧ (marked = true ∨ unmarked = true) ∧ i ≤ ordered
    then owner else agent

theorem shares (u : Bool) (n m i : Nat) (h : n ≤ m) (pos : 0 < i) :
    (charge «rav-sheshet» u true n m i = owner ↔ 1 ≤ i ∧ i ≤ n) ∧
    (charge «rav-sheshet» u true n m i = agent ↔ n < i ∧ i ≤ m) ∧
    (charge «rav-sheshet» u true n m i = guest ↔ m < i) := by
  unfold charge
  grind

theorem underdetermined (u : Bool) :
    charge «rav-sheshet» u true 1 2 1 = owner ∧
    charge «rav-sheshet» u true 1 2 2 = agent ∧
    charge «rav-sheshet» u true 1 2 3 = guest ∧
    (charge «rav-sheshet» u false 1 2 1 = owner ↔ u = true) := by
  cases u <;> simp [charge]

/- 21a:4–5,11–12. The owner remembered before the purchase.
The competent agent may have remembered as well. Hold fixed the
absence of further knowledge on the part of the shopkeeper. -/
def liable (reader : Person) (party : Party) (remembered redeemed spent : Bool) :=
  reader = «rav-sheshet» ∧ redeemed = false ∧
  ((party = agent ∧ remembered = false) ∨
    (party = merchant ∧ remembered = true ∧ spent = true))

theorem remembered_both (r s : Bool) :
    (liable «rav-sheshet» merchant r false s ↔ r = true ∧ s = true) ∧
    (liable «rav-sheshet» agent r false s ↔ r = false) := by
  simp [liable]

theorem first_exposure (r d s : Bool) :
    (∃ p, liable «rav-sheshet» p r d s) ↔ d = false ∧ (r = false ∨ s = true) := by
  constructor
  · rintro ⟨_,_,h,k⟩
    exact ⟨h,k.elim (fun x => Or.inl x.2) (fun x => Or.inr x.2.2)⟩
  · rintro ⟨h,k⟩
    cases r
    · exact ⟨agent,rfl,h,Or.inl ⟨rfl,rfl⟩⟩
    · simp at k
      exact ⟨merchant,rfl,h,Or.inr ⟨rfl,rfl,k⟩⟩

/- 21a:15–16, 21b:1–7. Distinguish obtaining the requested
value at a discount from losing the additional value obtainable
by spending the full sum. Use the local six-for-three example,
without assuming any exchange rate between dinars and sela. -/
def shortfall (speaker : Person) (budget spent : Nat) :=
  speaker = «rabbi-yehudah-b-ilai» ∧ 2 * spent < 2 * budget

theorem discount (b p : Nat) :
    (b ≤ 2 * p ∧ shortfall «rabbi-yehudah-b-ilai» b p) ↔
      b ≤ 2 * p ∧ p < b := by
  simp [shortfall]

theorem robe : 6 ≤ 2 * 3 ∧ shortfall «rabbi-yehudah-b-ilai» 6 3 ∧
    2 * 6 - 2 * 3 = 6 := by
  unfold shortfall
  decide

def fixed (explainer speaker : Person) (containers : Nat → Nat) :=
  explainer = «rav-pappa» ∧ speaker = «rabbi-yehudah-b-ilai» ∧
  ∀ n, containers n = n

theorem no_bulk_premium (f : Nat → Nat)
    (h : fixed «rav-pappa» «rabbi-yehudah-b-ilai» f) (p q : Nat) :
    f (p+q) = f p + f q ∧ ¬ f p + f q < f (p+q) := by
  simp [h.2.2]

end Talmud.Delegation
