import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChalitzahPanel
open Catalog

/- SOURCE: Jerusalem Yevamot 12:1:1–2, 12:5:1–2. Three lay judges
suffice. The first opinion rejects two and also three with one
relative or disqualified judge. Shimon and Yohanan HaSandlar
uphold both. Akiva upholds the particular private case.

MODELING: test what can be reconstructed *if* validity in these
examples were a threshold on panel size. Silence imposes no
constraint. The count is of qualified judges on the panel, with
no inference about the presence or absence of other witnesses. -/
inductive Panel where | layThree | pair | relative | unfit | privateCase
  deriving DecidableEq
open Panel

def seated : Panel → Nat
  | pair => 2
  | privateCase => 0
  | _ => 3

def qualified : Panel → Nat
  | relative | unfit => 2
  | c => seated c

def challenged (c : Panel) := c = pair ∨ c = relative ∨ c = unfit

def evidence (voice : Option Person) (c : Panel) (valid : Prop) :=
  (voice = none ∧ ((c = layThree ∧ valid) ∨ (challenged c ∧ ¬ valid))) ∨
  ((voice = some «shimon-bar-yochai» ∨ voice = some «rabbi-yohanan-hasandlar») ∧
    challenged c ∧ valid) ∨
  (voice = some Person.akiva ∧ c = privateCase ∧ valid)

def fits (voice : Option Person) (count : Panel → Nat) (n : Nat) :=
  ∀ c v, evidence voice c v → (v ↔ n ≤ count c)

def attribution9 : List String := ["רִבִּי", "בָּא", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "אִם", "יָבוֹא", "אֵלִיָּהוּ", "וְיֹאמַר", "שֶׁחוֹלְצִין", "בְּמַנְעָל", "שׁוֹמְעִין", "לוֹ.", "שֶׁאֵין", "חוֹלְצִין", "בְּסַנְדָּל", "אֵין", "שׁוֹמְעִין", "לוֹ.", "שֶׁהֲרֵי", "הָרַבִּים", "נָהֲגוּ", "לַחֲלוֹץ", "בְּסַנְדָּל.", "וְהַמִנְהָג", "מְבַטֵּל", "אֶת", "הַהֲלָכָה.", "רִבִּי", "זְעִירָה", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רַב.", "אִם", "יָבוֹא", "אֵלִיָּהוּ", "וְיֹאמַר", "שֶׁאֵין", "חוֹלְצִין", "בְּמַנְעָל", "שׁוֹמְעִין", "לוֹ.", "שֶׁאֵין", "חוֹלְצִין", "בְּסַנְדָּל", "אֵין", "שׁוֹמְעִין", "לוֹ.", "שֶׁהֲרֵי", "הָרַבִּים", "נָהֲגוּ", "לִהְיוֹת", "חוֹלְצִין", "בְּסַנְדָּל.", "וְהַמִנְהָג", "מְבַטֵּל", "אֶת", "הַהֲלָכָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution9.drop 0).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-zera» then decide ((attribution9.drop 29).take 2 = ["רִבִּי", "זְעִירָה"]) else
  false

theorem dispute_cases (c : Panel) :
    (evidence none c False ∧ evidence (some «shimon-bar-yochai») c True ∧
      evidence (some «rabbi-yohanan-hasandlar») c True) ↔ qualified c = 2 := by
  cases c <;> simp [evidence, challenged, qualified, seated]

theorem raw_count_impossible (classify : Nat → Prop) :
    ¬ (∀ c v, evidence none c v → (v ↔ classify (seated c))) := by
  intro h
  exact (h relative False (by simp [evidence, challenged])).mpr
    ((h layThree True (by simp [evidence])).mp trivial)

theorem first_threshold (n : Nat) : fits none qualified n ↔ n = 3 := by
  constructor
  · intro h
    have hi : n ≤ 3 := (h layThree True (by simp [evidence])).mp trivial
    have lo : ¬ n ≤ 2 := (h pair False (by simp [evidence, challenged])).mpr
    omega
  · rintro rfl c v h
    cases c <;> simp [evidence, challenged, qualified, seated] at h ⊢ <;> grind

theorem dissent_threshold (n : Nat) (p : Person)
    (hp : p = «shimon-bar-yochai» ∨ p = «rabbi-yohanan-hasandlar») :
    fits (some p) qualified n ↔ n ≤ 2 := by
  constructor
  · intro h
    exact (h pair True (by simp [evidence, challenged, hp])).mp trivial
  · intro hn c v h
    have ne : p ≠ Person.akiva := by rcases hp with rfl | rfl <;> decide
    cases c <;> simp [evidence, ne, challenged, qualified, seated, hn, hp] at h ⊢ <;> grind

theorem private_underdetermined (p : Person)
    (hp : p = «shimon-bar-yochai» ∨ p = «rabbi-yohanan-hasandlar») :
    ∃ a b, fits (some p) qualified a ∧ fits (some p) qualified b ∧
      a ≤ qualified privateCase ∧ ¬ b ≤ qualified privateCase := by
  exact ⟨0,2,(dissent_threshold _ p hp).mpr (by decide),
    (dissent_threshold _ p hp).mpr (by decide),by decide,by decide⟩

theorem private_precedent (n : Nat) :
    fits (some Person.akiva) qualified n ↔ n = 0 := by
  constructor
  · intro h
    exact Nat.eq_zero_of_le_zero ((h privateCase True (by simp [evidence])).mp trivial)
  · rintro rfl c v h
    simp [evidence, Person.akiva, «shimon-bar-yochai», «rabbi-yohanan-hasandlar»] at h
    exact iff_of_true h.2 (Nat.zero_le _)

/- SOURCE: 12:1:3–6. An analogy with monetary judgments answers
two attempted implications. The second clause of :6 reads בלילה
in Hebrew. The English repeats "two men" there, then resumes the
nighttime discussion. This is an analogy, not a general ruling. -/
structure Gates where
  converts : Prop
  two : Prop
  night : Prop

def civil : Gates := ⟨True,False,False⟩

theorem civil_counterexamples :
    ¬ (∀ g : Gates, g.converts → g.two) ∧ ¬ (∀ g : Gates, g.converts → g.night) :=
  ⟨fun h => h civil trivial, fun h => h civil trivial⟩

/- SOURCE: 12:1:9. Two transmissions in Rav's name about
hypothetical statements by Elijah. Each is indexed by one
transmitter. The Hebrew second chain says רבי ירמיה. No answer
is supplied for the opposite shoe statement in either report.
MODELING: a total response function can extend either report.
True in the second argument means permission is announced. -/
inductive Wear where | shoe | sandal deriving DecidableEq
open Wear

def report (via source visitor : Person) (listen : Wear → Bool → Prop) :=
  source = rav ∧ visitor = «elijah» ∧ ¬ listen sandal false ∧
  ((via = «rav-yehudah-b-yechezkel» ∧ listen shoe true) ∨
   (via = «rabbi-yirmeyah» ∧ listen shoe false))

theorem joint_extensions (listen : Wear → Bool → Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true) ∧
    ((report «rav-yehudah-b-yechezkel» rav «elijah» listen ∧
     report «rabbi-yirmeyah» rav «elijah» listen) ↔
    (¬ listen sandal false ∧ ∀ b, listen shoe b)) := by
  refine ⟨by decide, ?_⟩
  have ne : «rav-yehudah-b-yechezkel» ≠ «rabbi-yirmeyah» := by decide
  simp [report, ne, Ne.symm ne, Bool.forall_bool] <;> grind

theorem compatible_reports :
    (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true) ∧
    (∃ listen, report «rav-yehudah-b-yechezkel» rav «elijah» listen ∧
      report «rabbi-yirmeyah» rav «elijah» listen) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun w _ => w = shoe, (joint_extensions _).2.mpr ⟨by decide,fun _ => rfl⟩⟩

theorem no_uniform_deference (f : Bool → Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rav-zera» = true) ∧
    (¬ report «rabbi-yirmeyah» rav «elijah» (fun _ b => f b)) := by
  refine ⟨by decide, ?_⟩
  have ne : «rabbi-yirmeyah» ≠ «rav-yehudah-b-yechezkel» := by decide
  simp [report, ne] <;> grind

end Talmud.ChalitzahPanel
