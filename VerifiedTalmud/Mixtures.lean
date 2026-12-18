import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Kilayim 2:1

SOURCE: the local Guggenheimer Hebrew witness, especially 2:1:1–2 and 5–8.
The ordinary grain and pulse case concerns an accidental admixture.
The discussion at 2:1:3,5 excludes deliberate mixing. We do not treat
garden seeds, flax, or the sale and compensation questions.
-/

namespace Talmud.Mixtures
open Catalog

/-! ## Which quantity supplies the denominator? -/

inductive Wording
  | contains | fellInto
  deriving DecidableEq

/-- DISPUTE: Rabbi Mana distinguishes שיש בה from שנפל לתוכה.
Rabbi Yose son of Rabbi Abun gives one in twenty-four for both.
The closing explanation distinguishes detached from standing crops.
Keep Mana's report without identifying him with either catalog namesake. -/
inductive Report
  | mana
  | identified (p : Person)

/-- MODELING: compare the fraction of the final volume in each reading.
Both inputs are volumes in a common unit. Require a nonempty host.
The predicate tests the threshold alone, independently of the remedy. -/
def reaches (r : Report) (w : Wording) (host other : Nat) : Prop :=
  0 < host ∧
  match r with
  | .mana => host + other ≤ (if w = .contains then 24 else 25) * other
  | .identified p => p = «rebbi-yose-b-rebbu-abun» ∧ host + other ≤ 24 * other

def attribution2 : List String := ["הלכה:", "אֲנָן", "תַּנִּינָן", "שֶׁיֵּשׁ", "בָּהּ.", "אִית", "תַּנָּיֵי", "תַּנֵּי", "שֶׁנָּפַל", "לְתוֹכָהּ.", "אָמַר", "רִבִּי", "מָנָא", "מָאן", "דְּאָמַר", "שֶׁיֵּשׁ", "בָּהּ", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה.", "מָאן", "דְּאָמַר", "שֶׁנָּפַל", "לְתוֹכָהּ", "אֶחָד", "מֵעֶשְׂרִים", "וַחֲמִשָּׁה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בֵּין", "כְּמָאן", "דְּאָמַר", "שֶׁיֵּשׁ", "בָּהּ", "בֵּין", "כְּמָאן", "דְּאָמַר", "שֶׁנָּפַל", "לְתוֹכָהּ", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה.", "מַיי", "כְדוֹן", "מָאן", "דְּאָמַר", "שֶׁיֵּשׁ", "בָּהּ", "בְּתָלוּשׁ.", "מָאן", "דְּאָמַר", "שִֶׁנָּפַל", "לְתוֹכָהּ", "בִּמְחוּבָּר."]
def attribution6 : List String := ["יְמָעֵט.", "כְּאֵי", "זֶה", "צַד", "הוּא", "מְמָעֵט", "אוֹ", "פּוֹחֵת", "מִן", "הָרוֹבַע", "אוֹ", "מוֹסִיף", "עַל", "הַסְּאָה.", "לֹא", "כֶן", "אָמַר", "רִבִּי", "יוֹחָנָן", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כָּל", "הָאִיסּוּרִין", "שֶׁרִיבָה", "עֲלֵיהֶן", "שׁוֹגֵג", "מוּתָּר", "מֵזִיד", "אָסוּר.", "תַּמָּן", "אַתְּ", "מַרְבֶּה", "לְבַטֵּל", "אִיסּוּר", "תּוֹרָה.", "בְּרַם", "הָכָא", "אַתְּ", "מַרְבֶּה", "לְבַטֵּל", "מִפְּנֵי", "מַרְאִית", "הָעַיִן."]

def participant (p : Person) : Bool :=
  if p = «mana-grain-mixtures» then decide ((attribution2.drop 11).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 21).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 19).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem common_threshold (w : Wording) (host other : Nat)
    (h : reaches (.identified «rebbi-yose-b-rebbu-abun») w host other) :
    (participant «mana-grain-mixtures» = true) ∧
    (reaches .mana w host other) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [reaches] at * <;> omega

theorem disagreement_iff (w : Wording) (host other : Nat) :
    (participant «mana-grain-mixtures» = true) ∧
    ((reaches .mana w host other ∧
      ¬ reaches (.identified «rebbi-yose-b-rebbu-abun») w host other) ↔
      w = .fellInto ∧ 23 * other < host ∧ host ≤ 24 * other) := by
  refine ⟨by decide, ?_⟩
  cases w <;> simp [reaches] <;> omega

theorem quarter_into_full_seah (q : Nat) (hq : 0 < q) :
    (participant «mana-grain-mixtures» = true) ∧
    (reaches .mana .fellInto (24 * q) q ∧
    ¬ reaches (.identified «rebbi-yose-b-rebbu-abun») .fellInto (24 * q) q) := by
  refine ⟨by decide, ?_⟩
  exact (disagreement_iff _ _ _).2.mpr ⟨rfl, by omega, by omega⟩

/-! ## A quarter of a kav already contained in one seah -/

/-- SOURCE: 2:1:1,8. Both additional kinds are incompatible with the
host. Rabbi Shimon requires a single kind to reach the quarter. The
Sages aggregate. Rabbi Yose requires sorting even for a split quarter.
MODELING: test only the initial quarter, holding one seah fixed.
No inference about combining for permission in the later example. -/
inductive Position
  | sages | individual (p : Person)

def atQuarter (r : Position) (q x y : Nat) : Prop :=
  match r with
  | .sages => q ≤ x + y
  | .individual p =>
    (p = «shimon-bar-yochai» ∧ (q ≤ x ∨ q ≤ y)) ∨
    (p = «rabbi-yose-b-chalafta» ∧ q ≤ x + y)

theorem split_quarter_iff (q x y : Nat) (total : x + y = q) :
    (atQuarter .sages q x y ∧
     atQuarter (.individual «rabbi-yose-b-chalafta») q x y ∧
     ¬ atQuarter (.individual «shimon-bar-yochai») q x y) ↔
      0 < x ∧ 0 < y := by
  have diff : «shimon-bar-yochai» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [atQuarter, diff]
  omega

/-- SOURCE: פוחת מן הרובע או מוסיף על הסאה (2:1:6).
MODELING: begin with q units in 24q. Recompute the final volume
after taking out unwanted seed and/or adding the host kind.
The discussion gives the two methods separately. -/
def diminished (q removed added : Nat) : Prop :=
  removed ≤ q ∧ 24 * (q - removed) < 23 * q + added + (q - removed)

theorem diminution_iff (q removed added : Nat) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (diminished q removed added ↔ removed ≤ q ∧ (0 < removed ∨ 0 < added)) := by
  refine ⟨by decide, ?_⟩
  unfold diminished
  omega

/-- DISPUTE: 2:1:7 requires finishing the quarter for one additional
kind. For two, the text asks whether removing one kind suffices.
The alternatives below concern only that question. A smaller amount
present from the outset imposes no such duty. -/
inductive Completion
  | oneKind | everything

def sorted (p : Person) (answer : Completion) (q x y leftX leftY : Nat) : Prop :=
  p = «rabbi-yose-b-chalafta» ∧ leftX ≤ x ∧ leftY ≤ y ∧
  (x + y < q ∨ (leftX = 0 ∧ leftY = 0) ∨
    (answer = .oneKind ∧ 0 < x ∧ 0 < y ∧ (leftX = 0 ∨ leftY = 0)))

theorem partial_removal (answer : Completion) (q taken : Nat)
    (pos : 0 < taken) (partialOnly : taken < q) :
    (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-abahu» = true) ∧
    (diminished q taken 0 ∧
    ¬ sorted «rabbi-yose-b-chalafta» answer q q 0 (q - taken) 0) := by
  refine ⟨by decide, ?_⟩
  simp [sorted, (diminution_iff q taken 0).2]
  omega

theorem same_remainder (answer : Completion) (q rest : Nat)
    (pos : 0 < rest) (below : rest < q) :
    sorted «rabbi-yose-b-chalafta» answer q rest 0 rest 0 ∧
    ¬ sorted «rabbi-yose-b-chalafta» answer q q 0 rest 0 := by
  simp [sorted]
  omega

/-- MODELING: can a sorter finish within a budget of seed removed?
Use final quantities to allow partial sorting of either kind. -/
def feasible (p : Person) (answer : Completion) (x y budget : Nat) : Prop :=
  ∃ a b, sorted p answer (x + y) x y a b ∧ (x - a) + (y - b) ≤ budget

theorem unresolved_interval (x y budget : Nat) (hx : 0 < x) (hy : 0 < y) :
    (feasible «rabbi-yose-b-chalafta» .oneKind x y budget ∧
     ¬ feasible «rabbi-yose-b-chalafta» .everything x y budget) ↔
     min x y ≤ budget ∧ budget < x + y := by
  constructor
  · rintro ⟨⟨a, b, done, bound⟩, no⟩
    have upper : budget < x + y := by
      apply Nat.lt_of_not_ge
      intro ge
      exact no ⟨0, 0, by simp [sorted], by omega⟩
    simp [sorted] at done
    omega
  · rintro ⟨lower, upper⟩
    constructor
    · by_cases h : x ≤ y
      · exact ⟨0, y, by simp [sorted, hx, hy], by omega⟩
      · exact ⟨x, 0, by simp [sorted, hx, hy], by omega⟩
    · rintro ⟨a, b, done, bound⟩
      simp [sorted] at done
      omega

end Talmud.Mixtures
