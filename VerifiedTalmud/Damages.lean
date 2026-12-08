/-!
# Nezikin: the primary categories of damage (Bava Kamma, chapters 1, 2, 5, 6)

This file encodes *who pays how much* when a person's property causes damage.

Conventions used in every file of this project:

* `SOURCE:` marks a rule taken directly from a cited text.
* `DISPUTE:` marks a point on which named authorities disagree.  Disputes are
  never resolved silently: each one is a field of `Opinions`, so every theorem
  either quantifies over all opinions or names the opinion it depends on.
* `MODELING:` marks a choice made by the formalizer that the sources do not
  force (a simplification, or one reading among several).

Out of scope here: damage by a person (adam hamazik), the ransom (kofer) and
the stoning of an ox that kills, the thirty shekels for a slave, the five
headings of bodily injury (chapter 8), and courtyards shared by both parties.
-/

namespace Talmud.BavaKamma

/-! ## Liability fractions -/

/-- How much of the assessed damage is owed. -/
inductive Fraction
  | exempt  -- patur
  | half    -- chatzi nezek
  | full    -- nezek shalem
  deriving DecidableEq, Repr

/-- Numerical severity, used only to order the three fractions. -/
def Fraction.severity : Fraction → Nat
  | .exempt => 0
  | .half   => 1
  | .full   => 2

instance : LE Fraction := ⟨fun a b => a.severity ≤ b.severity⟩
instance : LT Fraction := ⟨fun a b => a.severity < b.severity⟩
instance (a b : Fraction) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.severity ≤ b.severity))
instance (a b : Fraction) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.severity < b.severity))

/-! ## The facts of a case -/

/-- Where the damage happened.
SOURCE: Mishnah BK 1:2 excludes "a domain that is exclusively the damager's". -/
inductive Domain
  | publicDomain  -- reshut harabim
  | victim  -- reshut hanizak (chatzer hanizak)
  | mazik   -- reshut hamazik, the damager's own exclusive domain
  deriving DecidableEq, Repr

/-- SOURCE: Mishnah BK 1:4 and 2:4: an animal is *tam* (innocuous) with respect
to goring-type acts until it has been warned, after which it is *muad*
(forewarned).  How it becomes muad is formalized in `Muad.lean`. -/
inductive Status
  | tam
  | muad
  deriving DecidableEq, Repr

/-- What was damaged. -/
inductive Victim
  | animal
  | vessels  -- kelim: inanimate goods
  | person
  deriving DecidableEq, Repr

/-- What happened to the victim.  Only the pit distinguishes these. -/
inductive Harm
  | death   -- for vessels: destruction
  | injury
  deriving DecidableEq, Repr

/-- The cause of the damage.

SOURCE: Mishnah BK 1:1 lists four primary categories (avot nezikin): the ox,
the pit, the *maveh* and the fire.
DISPUTE (BK 3b): Rav reads *maveh* as a person and "the ox" as covering horn,
tooth and foot; Shmuel reads *maveh* as tooth and "the ox" as foot.
MODELING: we sidestep the lexical dispute and list horn, tooth and foot
separately, as the Gemara itself does (BK 2b onward).  Both readings agree on
the laws of each. -/
inductive Agent
  /-- Keren, "horn": damage the animal does with intent to harm or in an
  unusual way.  SOURCE: Mishnah BK 1:4 lists goring, pushing, biting, crouching
  and kicking. -/
  | keren (status : Status)
  /-- Shen, "tooth": the animal eats what is fit for it (Mishnah BK 1:4, 2:2). -/
  | shen
  /-- Regel, "foot": the animal breaks things as it walks normally
  (Mishnah BK 1:4, 2:1). -/
  | regel
  /-- Tzrorot, "pebbles": the animal's normal walking kicks up something that
  flies off and breaks a vessel (Mishnah BK 2:1). -/
  | tzrorot
  /-- Bor, "pit", with its depth in handbreadths (Mishnah BK 5:5). -/
  | bor (depthTefachim : Nat)
  /-- Esh, "fire".  `hidden` says whether the thing burned was concealed
  (tamun), for instance vessels inside a stack of grain (Mishnah BK 6:5). -/
  | esh (hidden : Bool)
  deriving DecidableEq, Repr

structure Case where
  agent  : Agent
  domain : Domain
  victim : Victim
  harm   : Harm
  deriving DecidableEq, Repr

/-! ## Disputes -/

/-- DISPUTE, Mishnah BK 2:5: a tam ox gores in the victim's own domain.
Rabbi Tarfon: full damage.  The Sages: half damage. -/
inductive KerenInVictimDomain
  | tarfon
  | sages
  deriving DecidableEq, Repr

/-- DISPUTE, Mishnah BK 5:6 with BK 53b: vessels broken in a pit.
The Sages exempt ("an ox, and not a person; a donkey, and not vessels").
Rabbi Yehuda holds the pit's owner liable for vessels. -/
inductive VesselsInPit
  | yehuda
  | sages
  deriving DecidableEq, Repr

/-- DISPUTE, Mishnah BK 6:5: fire burns something hidden in a stack.
Rabbi Yehuda: he pays for what was inside.  The Sages: he pays only for the
stack as a stack of wheat or barley.
MODELING: the Sages concede that one who burns a building pays for its
contents, since people do keep things in houses.  That case is not modeled. -/
inductive HiddenInFire
  | yehuda
  | sages
  deriving DecidableEq, Repr

/-- One choice for each dispute. -/
structure Opinions where
  kerenInVictimDomain : KerenInVictimDomain
  vesselsInPit        : VesselsInPit
  hiddenInFire        : HiddenInFire
  deriving DecidableEq, Repr

/-- MODELING: the accepted halakha follows the Sages on all three points, as
codified by Rambam (Hilkhot Nizkei Mamon 1:2, 13:1, 14:8-9).  The chapter
references to Rambam were written from memory and should be checked. -/
def halakha : Opinions := ⟨.sages, .sages, .sages⟩

/-! ## The rules -/

/-- Liability of one who dug or left open a pit.

SOURCE: Mishnah BK 5:5: the pit of the Torah is ten handbreadths deep, enough
to kill.  If it is shallower and the animal died he is exempt; if it was
injured he is liable.
SOURCE: Mishnah BK 5:6 and BK 28b, 53b: "an ox, and not a person; a donkey, and
not vessels" (Exodus 21:33).  The exemption for a person is from death only;
for a person's injuries the pit's owner is liable (BK 28b; Mishnah BK 3:1). -/
def pitLiability (o : Opinions) (depth : Nat) : Victim → Harm → Fraction
  | .person,  .death  => .exempt
  | .person,  .injury => .full
  | .vessels, _       => if o.vesselsInPit = .yehuda then .full else .exempt
  | .animal,  .death  => if 10 ≤ depth then .full else .exempt
  | .animal,  .injury => .full

/-- The liability table.

SOURCES, by line:
* damager's own domain: Mishnah BK 1:2.
* muad horn: Mishnah BK 1:4, "the forewarned ox pays full damage".
* tam horn: Exodus 21:35; Mishnah BK 1:4 and 2:5, half damage in the public
  domain; in the victim's domain it is the dispute of Rabbi Tarfon and the Sages.
* tooth and foot: Mishnah BK 1:4 (forewarned from the start), 2:1, 2:2; exempt
  in the public domain ("and it consumes in *another's* field", Exodus 22:4;
  BK 19b-21b).
* pebbles: Mishnah BK 2:1, half damage; a derivative of foot, so exempt in the
  public domain (BK 3b, 19a).
* fire: Exodus 22:5; Mishnah BK 6:4-5.

MODELING: for the pit and for fire, `domain` records only whether the damage
occurred in the damager's own exclusive domain (exempt) or not.  The detailed
rules about a pit in one's own domain that opens onto the street, or that one
has declared ownerless (BK 49b-50a), are not modeled.

MODELING: the eater of something unfit for it (a garment, vessels) pays half
damage (Mishnah BK 2:2).  That is an unusual act, so it is entered as
`keren .tam`, not as `shen`.  Whether it is liable in the public domain is
disputed by Rav and Shmuel (BK 19b-20a) and is not modeled separately. -/
def liability (o : Opinions) (c : Case) : Fraction :=
  match c.domain with
  | .mazik => .exempt
  | d =>
    match c.agent with
    | .keren .muad => .full
    | .keren .tam  =>
        if d = .victim ∧ o.kerenInVictimDomain = .tarfon then .full else .half
    | .shen    => if d = .victim then .full else .exempt
    | .regel   => if d = .victim then .full else .exempt
    | .tzrorot => if d = .victim then .half else .exempt
    | .bor depth => pitLiability o depth c.victim c.harm
    | .esh hidden =>
        if hidden = true ∧ o.hiddenInFire = .sages then .exempt else .full

/-- SOURCE: Mishnah BK 2:2: an animal that ate in the public domain is exempt
from the damage but "pays what it benefited" (mah shenehenit). -/
def paysBenefitOnly (c : Case) : Prop :=
  c.agent = .shen ∧ c.domain = .publicDomain

/-! ## Theorems -/

section Horn

/-- Mishnah BK 2:5, first clause: a tam that gores in the public domain pays
half damage.  Nobody disputes this. -/
theorem tam_public_half (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.keren .tam, .publicDomain, v, h⟩ = .half := by
  simp [liability]

/-- Mishnah BK 1:4: a muad pays full damage wherever it is liable at all. -/
theorem muad_full (o : Opinions) (d : Domain) (v : Victim) (h : Harm)
    (hd : d ≠ .mazik) :
    liability o ⟨.keren .muad, d, v, h⟩ = .full := by
  cases d <;> simp_all [liability]

/-- Rabbi Tarfon's ruling in Mishnah BK 2:5. -/
theorem tarfon_victim_domain_full (o : Opinions) (v : Victim) (h : Harm)
    (ho : o.kerenInVictimDomain = .tarfon) :
    liability o ⟨.keren .tam, .victim, v, h⟩ = .full := by
  simp [liability, ho]

/-- The Sages' ruling in Mishnah BK 2:5. -/
theorem sages_victim_domain_half (o : Opinions) (v : Victim) (h : Harm)
    (ho : o.kerenInVictimDomain = .sages) :
    liability o ⟨.keren .tam, .victim, v, h⟩ = .half := by
  simp [liability, ho]

/-- According to the Sages a tam never pays more than half, anywhere. -/
theorem sages_tam_at_most_half (o : Opinions) (d : Domain) (v : Victim) (h : Harm)
    (ho : o.kerenInVictimDomain = .sages) :
    liability o ⟨.keren .tam, d, v, h⟩ ≤ .half := by
  cases d <;> simp [liability, ho] <;> decide

/-- Becoming muad never lowers liability, on any opinion. -/
theorem muad_at_least_tam (o : Opinions) (d : Domain) (v : Victim) (h : Harm) :
    liability o ⟨.keren .tam, d, v, h⟩ ≤ liability o ⟨.keren .muad, d, v, h⟩ := by
  cases d <;> simp only [liability] <;> (try split) <;> decide

/-- Mishnah BK 1:4 lists "the ox that damages in the victim's domain" among the
things that are muad.  The Gemara (BK 15b, 24b) attributes that line to Rabbi
Tarfon.  Formally: a tam in the victim's domain is treated exactly like a muad
if and only if one follows Rabbi Tarfon. -/
theorem mishnah_1_4_is_tarfon (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.keren .tam, .victim, v, h⟩ = liability o ⟨.keren .muad, .victim, v, h⟩
      ↔ o.kerenInVictimDomain = .tarfon := by
  cases hk : o.kerenInVictimDomain <;> simp [liability, hk]

end Horn

section ToothAndFoot

/-- Mishnah BK 2:1-2: tooth and foot pay full damage in the victim's domain. -/
theorem tooth_foot_victim_full (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.shen, .victim, v, h⟩ = .full ∧
    liability o ⟨.regel, .victim, v, h⟩ = .full := by
  simp [liability]

/-- BK 19b-21b: tooth and foot are exempt in the public domain. -/
theorem tooth_foot_public_exempt (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.shen, .publicDomain, v, h⟩ = .exempt ∧
    liability o ⟨.regel, .publicDomain, v, h⟩ = .exempt := by
  simp [liability]

/-- Mishnah BK 2:1: pebbles pay half damage, half of what the foot itself pays. -/
theorem pebbles_half (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.tzrorot, .victim, v, h⟩ = .half := by
  simp [liability]

/-- Pebbles never incur more than the foot they derive from. -/
theorem pebbles_le_foot (o : Opinions) (d : Domain) (v : Victim) (h : Harm) :
    liability o ⟨.tzrorot, d, v, h⟩ ≤ liability o ⟨.regel, d, v, h⟩ := by
  cases d <;> simp [liability] <;> decide

end ToothAndFoot

section Comparisons

/-- The first premise of Rabbi Tarfon's argument (Mishnah BK 2:5): in the public
domain the Torah is lenient with tooth and foot and strict with horn. -/
theorem public_horn_stricter_than_tooth (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.shen, .publicDomain, v, h⟩ < liability o ⟨.keren .tam, .publicDomain, v, h⟩ := by
  simp [liability]; decide

/-- According to the Sages the order flips in the victim's domain: there tooth
is strictly more severe than a tam's horn.  So for the Sages neither category
is uniformly the stricter one. -/
theorem sages_victim_tooth_stricter_than_horn (o : Opinions) (v : Victim) (h : Harm)
    (ho : o.kerenInVictimDomain = .sages) :
    liability o ⟨.keren .tam, .victim, v, h⟩ < liability o ⟨.shen, .victim, v, h⟩ := by
  simp [liability, ho]; decide

/-- According to Rabbi Tarfon horn is at least as severe as tooth and as foot
in every domain.  This is the conclusion his kal vachomer aims at. -/
theorem tarfon_horn_dominates (o : Opinions) (s : Status) (d : Domain)
    (v : Victim) (h : Harm) (ho : o.kerenInVictimDomain = .tarfon) :
    liability o ⟨.shen, d, v, h⟩ ≤ liability o ⟨.keren s, d, v, h⟩ ∧
    liability o ⟨.regel, d, v, h⟩ ≤ liability o ⟨.keren s, d, v, h⟩ := by
  cases d <;> cases s <;> simp [liability, ho] <;> decide

end Comparisons

section General

/-- Mishnah BK 1:2: nothing is owed for damage inside the damager's own
exclusive domain.  (He can say: what was your property doing in my domain?
BK 13b, 23b.) -/
theorem exempt_in_own_domain (o : Opinions) (a : Agent) (v : Victim) (h : Harm) :
    liability o ⟨a, .mazik, v, h⟩ = .exempt := by
  simp [liability]

/-- The dispute of Rabbi Tarfon and the Sages is tightly localized: two sets of
opinions that differ only on that point give different rulings in exactly one
kind of case, a tam's horn in the victim's domain. -/
theorem tarfon_sages_differ_only_in_victim_domain
    (p : VesselsInPit) (f : HiddenInFire) (c : Case) :
    liability ⟨.tarfon, p, f⟩ c ≠ liability ⟨.sages, p, f⟩ c
      ↔ c.agent = .keren .tam ∧ c.domain = .victim := by
  obtain ⟨a, d, v, h⟩ := c
  have hp : ∀ n, pitLiability ⟨.tarfon, p, f⟩ n v h = pitLiability ⟨.sages, p, f⟩ n v h :=
    fun _ => rfl
  cases d <;> cases a <;> first
    | (simp [liability, hp]; done)
    | (rename_i s; cases s <;> simp [liability])

/-- Holding the other disputes fixed, Rabbi Tarfon is never more lenient than
the Sages. -/
theorem sages_le_tarfon (p : VesselsInPit) (f : HiddenInFire) (c : Case) :
    liability ⟨.sages, p, f⟩ c ≤ liability ⟨.tarfon, p, f⟩ c := by
  obtain ⟨a, d, v, h⟩ := c
  cases d <;> cases a <;>
    first
      | exact Nat.le_refl _
      | (rename_i s; cases s <;> first | exact Nat.le_refl _ | exact Nat.le_succ _)

end General

section Pit

/-- Mishnah BK 5:5: an animal dies in a pit ten handbreadths deep: liable. -/
theorem pit_ten_death_liable (o : Opinions) (depth : Nat) (hd : 10 ≤ depth) :
    liability o ⟨.bor depth, .publicDomain, .animal, .death⟩ = .full := by
  simp [liability, pitLiability, hd]

/-- Mishnah BK 5:5: an animal dies in a shallower pit: exempt. -/
theorem pit_shallow_death_exempt (o : Opinions) (depth : Nat) (hd : depth < 10) :
    liability o ⟨.bor depth, .publicDomain, .animal, .death⟩ = .exempt := by
  have : ¬ 10 ≤ depth := by omega
  simp [liability, pitLiability, this]

/-- Mishnah BK 5:5: an animal is injured in a pit of any depth: liable. -/
theorem pit_injury_liable (o : Opinions) (depth : Nat) :
    liability o ⟨.bor depth, .publicDomain, .animal, .injury⟩ = .full := by
  simp [liability, pitLiability]

/-- BK 28b: no pit, however deep, makes its owner liable for a person's death,
on any opinion. -/
theorem pit_person_death_exempt (o : Opinions) (depth : Nat) (d : Domain) :
    liability o ⟨.bor depth, d, .person, .death⟩ = .exempt := by
  cases d <;> simp [liability, pitLiability]

/-- Mishnah BK 5:6: "an ox and its gear fell in: liable for the animal, exempt
for the gear."  This is the Sages' view. -/
theorem pit_ox_and_gear (o : Opinions) (depth : Nat) (hd : 10 ≤ depth)
    (ho : o.vesselsInPit = .sages) :
    liability o ⟨.bor depth, .publicDomain, .animal, .death⟩ = .full ∧
    liability o ⟨.bor depth, .publicDomain, .vessels, .death⟩ = .exempt := by
  simp [liability, pitLiability, hd, ho]

/-- BK 53b: Rabbi Yehuda holds him liable for the gear as well. -/
theorem pit_vessels_yehuda (o : Opinions) (depth : Nat) (h : Harm)
    (ho : o.vesselsInPit = .yehuda) :
    liability o ⟨.bor depth, .publicDomain, .vessels, h⟩ = .full := by
  simp [liability, pitLiability, ho]

/-- A pit never produces half damage: it is all or nothing, on every opinion. -/
theorem pit_never_half (o : Opinions) (depth : Nat) (d : Domain) (v : Victim) (h : Harm) :
    liability o ⟨.bor depth, d, v, h⟩ ≠ .half := by
  cases d <;> cases v <;> cases h <;> simp only [liability, pitLiability] <;>
    (try split) <;> simp

end Pit

section Fire

/-- Fire pays full damage for what was in the open, on every opinion. -/
theorem fire_open_full (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.esh false, .victim, v, h⟩ = .full := by
  simp [liability]

/-- Mishnah BK 6:5: the dispute about hidden goods. -/
theorem fire_hidden (o : Opinions) (v : Victim) (h : Harm) :
    liability o ⟨.esh true, .victim, v, h⟩ =
      (match o.hiddenInFire with | .sages => .exempt | .yehuda => .full) := by
  cases hf : o.hiddenInFire <;> simp [liability, hf]

end Fire

section Halakha

/-- Under the accepted halakha, half damage arises in exactly two ways: a tam's
horn and pebbles. -/
theorem halakha_half_iff (c : Case) :
    liability halakha c = .half ↔
      c.domain ≠ .mazik ∧
      (c.agent = .keren .tam ∨ (c.agent = .tzrorot ∧ c.domain = .victim)) := by
  obtain ⟨a, d, v, h⟩ := c
  cases d <;> cases a <;> (try (rename_i s; cases s)) <;> cases v <;> cases h <;>
    simp [liability, halakha, pitLiability]
  all_goals (split <;> simp)

end Halakha

end Talmud.BavaKamma
