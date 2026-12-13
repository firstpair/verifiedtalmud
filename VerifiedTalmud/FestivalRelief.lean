import VerifiedTalmud.Catalog

namespace Talmud.FestivalRelief
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Moed Katan 3:1:5,12,14,16.
Distinct grounds for relief. Times are days, the first day of
the ban counts as day one, and festival intervals are half-open. -/

def window (start stop : Nat) (event : Nat) := start ≤ event ∧ event < stop

def banCase (start stop imposed allowed : Nat) :=
  imposed ≤ allowed ∧ allowed < start ∧ window start stop (imposed + 29)

def vowCase (start stop asked found : Nat) :=
  asked < start ∧ window start stop found

theorem ban_dates (start stop imposed : Nat) :
    (∃ allowed, banCase start stop imposed allowed) ↔
      imposed < start ∧ start ≤ imposed + 29 ∧ imposed + 29 < stop := by
  unfold banCase window
  constructor
  · rintro ⟨_,_,_,_⟩
    omega
  · exact fun h => ⟨imposed,Nat.le_refl _,h⟩

theorem defer_resolution (start stop asked earliest : Nat) :
    (∃ found, earliest ≤ found ∧ vowCase start stop asked found) ↔
      asked < start ∧ max earliest start < stop := by
  unfold vowCase window
  constructor
  · rintro ⟨_,_,_,_⟩
    omega
  · intro h
    exact ⟨max earliest start,by omega,by omega,by omega,by omega⟩

/-- 3:1:12. One of those who imposed a ban died. Compare the
unqualified bar with the exception in the presence of the patriarch.
The qualification concerning reform limits what the contrary case proves. -/
inductive Release where | never | patriarch | reformed
  deriving DecidableEq

def source : Release → Option Person
  | .never => none
  | .patriarch => some «rabbi-yehoshua-b-levi»
  | .reformed => some «rebbi-abba-b-rebbi-mamal»

def possible (r : Release) (present reform : Bool) : Prop :=
  match r with
  | .never => False
  | .patriarch => present
  | .reformed => present ∧ reform

theorem unresolved_case (a b : Release) (x : source a = some «rabbi-yehoshua-b-levi»)
    (y : source b = some «rebbi-abba-b-rebbi-mamal») (p r : Bool) :
    (possible a p r ∧ ¬ possible b p r) ↔ p ∧ r = false := by
  cases a <;> cases b <;>
    simp [source,«rabbi-yehoshua-b-levi»,«rebbi-abba-b-rebbi-mamal»,possible] at * <;> grind

theorem missed_condition (a : Release) (x : source a = some «rebbi-abba-b-rebbi-mamal») :
    (∀ p, possible a p false ↔ possible .never p false) ∧
    (∃ p, possible a p true ∧ ¬ possible .never p true) := by
  cases a <;> simp [source,«rabbi-yehoshua-b-levi»,«rebbi-abba-b-rebbi-mamal»,possible] at *

/-- 3:1:16. Compare two affirmative leniency directives.
A directive confined to mourning is silent on the other context. -/
inductive Directive where | both | mourning
  deriving DecidableEq

def chain : Directive → Person × Person
  | .both => («rav-chiya-b-ashi», «rav»)
  | .mourning => («rabbi-shimon-b-abba», «rabbi-yehoshua-b-levi»)

def fits (d : Directive) (holiday grief : Bool) :=
  grief ∧ (d = .both → holiday = true)

theorem scope_of_leniency (x y : Directive)
    (a : chain x = («rav-chiya-b-ashi», «rav»))
    (b : chain y = («rabbi-shimon-b-abba», «rabbi-yehoshua-b-levi»)) (h g : Bool) :
    (fits y h g ∧ ¬ fits x h g) ↔ g ∧ h = false := by
  cases x <;> cases y <;>
    simp [chain,«rav-chiya-b-ashi»,«rabbi-shimon-b-abba»,fits] at * <;> grind

theorem mourning_not_dispositive (v : Directive)
    (h : chain v = («rabbi-shimon-b-abba», «rabbi-yehoshua-b-levi»)) :
    ∀ answer, ∃ g, fits v answer g := by
  cases v <;> simp [chain,«rav-chiya-b-ashi»,«rabbi-shimon-b-abba»,fits] at *

/-- The same report of permission on two topics can have one
delegation or two. Compare the observations needed to separate them. -/
inductive Account where | onePair | twoPairs
  deriving DecidableEq

def voice : Account → Person
  | .onePair => «rabbi-yitzhak-b-nahman»
  | .twoPairs => «rabbi-simon»

def inquiries (a : Account) (topic : Bool) : Nat :=
  if a = .onePair ∨ topic then 1 else 2

theorem identifying_delegations (v : Account)
    (h : voice v = «rabbi-yitzhak-b-nahman») (a : Account) :
    (∀ t u, inquiries a t = inquiries a u) ↔ a = v := by
  cases v <;> simp [voice,«rabbi-yitzhak-b-nahman»,«rabbi-simon»] at h
  constructor
  · intro same
    have k := same false true
    cases a <;> simp [inquiries] at *
  · rintro rfl
    simp [inquiries]

/-- The two visitors saw different conduct on the same occasion.
The actor appeals to closeness, without announcing a legal ruling. -/
inductive Visit where | first | second
  deriving DecidableEq

def visitor : Visit → Person
  | .first => «rabbi-elazar-b-pedat»
  | .second => «rebbi-nathan-b-abba»

def concealed (visit : Visit) := visit = .second

theorem no_verdict_only_explanation (a b : Visit)
    (x : visitor a = «rabbi-elazar-b-pedat») (y : visitor b = «rebbi-nathan-b-abba»)
    (sameRuling : Bool) :
    ¬ ∃ f : Bool → Prop, (f sameRuling ↔ concealed a) ∧ (f sameRuling ↔ concealed b) := by
  cases a <;> cases b <;>
    simp [visitor,«rabbi-elazar-b-pedat»,«rebbi-nathan-b-abba»,concealed] at *

end Talmud.FestivalRelief
