import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Terumot 6:1–3

MODELING: the amount due, its allocation, and the effectiveness of
the payment are separate questions. Use common units for value and
allow only exact fifths on the chosen scale.
-/

namespace Talmud.Restitution
open Catalog
set_option autoImplicit false

/-- SOURCE: 6:1:1–2. The principal together with the addition makes
five shares. A further fifth is conditional on a second occurrence. -/
def fifth (principal extra : Nat) : Prop := principal + extra = 5 * extra

def attribution6 : List String := ["תַּנֵּי", "אָכַל", "תְּרוּמָה", "טְמֵאָה", "מְשַׁלֵּם", "חוּלִין", "טְהוֹרִין", "וְאִם", "שִׁילֵּם", "חוּלִין", "טְמֵאִין", "יָצָא.", "רִבִּי", "נָתָן", "אוֹמֵר", "סוּמָּכוֹס", "אוֹמֵר", "שׁוֹגֵג", "מַה", "שֶׁעָשָׂה", "עָשׂוּי", "מֵזִיד", "לֹא", "עָשָׂה", "כְּלוּם.", "תַּמָּן", "תַּנִּינָן", "אֵין", "תּוֹרְמִין", "מִן", "הַטָּמֵא", "עַל", "הַטָּהוֹר.", "תַּנֵי", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "אִם", "תָּרַם", "מִן", "הַטָּמֵא", "עַל", "הַטָּהוֹר", "בֵּין", "בְּשׁוֹגֵג", "בֵּין", "בְּמֵזִיד", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "אַתְיָא", "דִיחִידָאָה", "דְהָכָא", "כִּסְתָמָא", "דְתַמָּן", "וִיחִידָאָה", "דְתַמָּן", "כִּסְתָמָא", "דְהָכָא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((attribution6.drop 12).take 2 = ["רִבִּי", "נָתָן"]) else
  false

theorem fifth_of_total (principal extra : Nat) :
    fifth principal extra ↔ principal = 4 * extra := by
  unfold fifth
  omega

theorem repeated_fifth (principal extra next : Nat)
    (a : fifth principal extra) (b : fifth extra next) :
    principal = 16 * next ∧ principal + extra + next = 21 * next := by
  unfold fifth at *
  omega

/-- DISPUTE: 6:1:6. After inadvertently consuming impure terumah,
was a payment in impure ordinary produce effective after the fact?
The intent variable concerns the payment, not the original consumption.
For comparison take the separate case of setting aside impure
terumah for pure produce. The discussion pairs the views crosswise. -/
inductive Act where
  | repay | separate
  deriving DecidableEq

def effective (act : Act) (sage : Option Person) (intentional : Bool) : Prop :=
  match act with
  | .repay => sage = none ∨ (sage = some «sumkhos» ∧ intentional = false)
  | .separate => sage = some «rabbi-yose-b-chalafta» ∨
      (sage = none ∧ intentional = false)

theorem crossed_opinions (intentional : Bool) :
    (participant «rabbi-natan-habavli» = true) ∧
    ((effective .repay (some «sumkhos») intentional ↔
      effective .separate none intentional) ∧
    (effective .repay none intentional ↔
      effective .separate (some «rabbi-yose-b-chalafta») intentional)) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

theorem intent_matters (intentional : Bool) :
    (participant «rabbi-natan-habavli» = true) ∧
    ((effective .separate (some «rabbi-yose-b-chalafta») intentional ∧
     ¬ effective .repay (some «sumkhos») intentional) ↔ intentional = true) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

/-- SOURCE: 6:2:1. Monetary equivalents record the two contributions
to restitution and a separate reimbursement of the diners by the host.
The valuation of that meal is left open as in the discussion. -/
structure Transfers where
  hostToPriest : Nat
  dinersToPriest : Nat
  hostToDiners : Nat

def mealRule (view : Option Person) (principal extra meal : Nat) (t : Transfers) : Prop :=
  (view = some «rabbi-meir» ∧ t = ⟨principal, extra, 0⟩) ∨
  (view = none ∧ t = ⟨0, principal + extra, meal⟩)

theorem unchanged_restitution (principal extra meal : Nat) (m s : Transfers)
    (hm : mealRule (some «rabbi-meir») principal extra meal m)
    (hs : mealRule none principal extra meal s) (h : fifth principal extra) :
    m.hostToPriest + m.dinersToPriest = 5 * extra ∧
    s.hostToPriest + s.dinersToPriest = 5 * extra := by
  simp [mealRule] at hm hs
  subst m
  subst s
  unfold fifth at h
  simp [h]

theorem equal_net_costs (principal extra meal : Nat) (m s : Transfers)
    (hm : mealRule (some «rabbi-meir») principal extra meal m)
    (hs : mealRule none principal extra meal s) :
    (m.hostToPriest + m.hostToDiners = s.hostToPriest + s.hostToDiners ∧
     m.dinersToPriest + s.hostToDiners = s.dinersToPriest + m.hostToDiners) ↔
      meal = principal := by
  simp [mealRule] at hm hs
  subst m
  subst s
  simp
  omega

/-- SOURCE: 6:2:3. Rabbi Yannai separates the volume and value
thresholds. At both thresholds preserve the two reports involving
Rabbi Yoḥanan separately. None means that this case is outside the
three combinations treated here. No allocation of fifths is inferred. -/
inductive Recipient where
  | sanctuary | tribe
  deriving DecidableEq

def destination (teacher : Person) (reporter : Option Person) (olive peruta : Bool) : Option Recipient :=
  if teacher ≠ «rabbi-yannai» then none else
  match olive, peruta with
  | false, false => none
  | true, false => some .sanctuary
  | false, true => some .tribe
  | true, true => if reporter = some «rabbi-shimon-b-abba» then some .sanctuary
      else if reporter = some «rabbi-yochanan-b-napacha» then some .tribe else none

theorem reports_diverge (olive peruta : Bool) :
    destination «rabbi-yannai» (some «rabbi-shimon-b-abba») olive peruta ≠
      destination «rabbi-yannai» (some «rabbi-yochanan-b-napacha») olive peruta ↔
      olive = true ∧ peruta = true := by
  cases olive <;> cases peruta <;> decide

theorem count_insufficient (reporter : Option Person) :
    ¬ ∃ predict : Nat → Option Recipient, ∀ olive peruta : Bool,
      predict (olive.toNat + peruta.toNat) = destination «rabbi-yannai» reporter olive peruta := by
  rintro ⟨predict,h⟩
  have x := h true false
  have y := h false true
  simp [destination] at x y
  rw [x] at y
  contradiction

/-- DISPUTE: 6:3:1. Restrict to otherwise acceptable substitutes
of at least equal quality. An improvement is required across kinds. -/
def replace (view : Person) (sameKind : Bool) (old new : Nat) : Prop :=
  old ≤ new ∧
    ((view = «rabbi-eliezer-b-hyrcanus» ∧ (sameKind = true ∨ old < new)) ∨
     (view = «rabbi-akiva» ∧ sameKind = true))

theorem better_substitute (sameKind : Bool) (old new : Nat) :
    (replace «rabbi-eliezer-b-hyrcanus» sameKind old new ∧
      ¬ replace «rabbi-akiva» sameKind old new) ↔
      sameKind = false ∧ old < new := by
  cases sameKind <;> simp [replace, «rabbi-eliezer-b-hyrcanus», «rabbi-akiva»] <;> omega

end Talmud.Restitution
