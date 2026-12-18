import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Terumot 4:6–7 and Maaser Sheni 3:6

The total includes the terumah. Arithmetic eligibility to lift the
terumah is distinct from deciding which items may be counted together,
and from the act of removing the priestly portion.
-/

namespace Talmud.Terumot
open Catalog

/-! ## Terumot 4:6:1–2 -/

/-- DISPUTE: Rabbi Eliezer requires 101, Rabbi Yehoshua anything
above 100, Rabbi Yose ben Meshullam a kav beyond 100 seah. The last
reading is expressly endorsed in the local Jerusalem discussion.
MODELING: exactly one seah of terumah. The positive parameter s counts
equal measuring units per seah. One kav is one sixth of a seah. -/
def lifts (p : Person) (s total : Nat) : Prop :=
  (p = «rabbi-eliezer-b-hyrcanus» ∧ 101 * s ≤ total) ∨
  (p = «rabbi-yehoshua-b-hananyah» ∧ 100 * s < total) ∨
  (p = «rabbi-yose-b-hameshullam» ∧ 601 * s ≤ 6 * total)

private theorem eliezer (s n : Nat) :
    lifts «rabbi-eliezer-b-hyrcanus» s n ↔ 101 * s ≤ n := by
  simp [lifts, show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yehoshua-b-hananyah» by decide,
    show «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-yose-b-hameshullam» by decide]

private theorem yehoshua (s n : Nat) :
    lifts «rabbi-yehoshua-b-hananyah» s n ↔ 100 * s < n := by
  simp [lifts, show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-eliezer-b-hyrcanus» by decide,
    show «rabbi-yehoshua-b-hananyah» ≠ «rabbi-yose-b-hameshullam» by decide]

private theorem yose (s n : Nat) :
    lifts «rabbi-yose-b-hameshullam» s n ↔ 601 * s ≤ 6 * n := by
  simp [lifts, show «rabbi-yose-b-hameshullam» ≠ «rabbi-eliezer-b-hyrcanus» by decide,
    show «rabbi-yose-b-hameshullam» ≠ «rabbi-yehoshua-b-hananyah» by decide]

def attribution3 : List String := ["וְהַלְּבָנוֹת", "מַעֲלוֹת", "אֶת", "הַשְּׁחוֹרוֹת.", "אָמַר", "רִבִּי", "לָעְזָר", "כָּךְ", "הָיָה", "רִבִּי", "לִיעֶזֶר", "מֵשִׁיב", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ", "וְהַלְּבָנוֹת", "מַעֲלוֹת", "אֶת", "הַשְּׁחוֹרוֹת", "מִילְתֵיהּ", "אָמַר", "בְּיָדוּעַ", "מַה", "נָפְלוּ", "מַעֲלוֹת", "זוֹ", "אֶת", "זוֹ.", "כַּהֲנָא", "אָמַר", "אֵין", "מַעֲלוֹת.", "עַל", "דַּעְתֵּיהּ", "דְּכַהֲנָא", "מַה", "בֵּין", "רִבִּי", "יְהוֹשֻׁעַ", "לְרִבִּי", "עֲקִיבָה", "בְּשֶׁיָּדַע", "וְשָׁכַח.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "מַעֲלֶה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "עֲקִיבָה", "אֵינוֹ", "מַעֲלֶה.", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְהִיא", "שֶׁנָּפְלָה", "שְׁחוֹרָה", "אַחַת", "לְתוֹךְ", "שְׁתַּיִם", "לְבָנוֹת", "כְּדֵי", "שֶׁתִּיבָּטֵל", "בְּרוֹב.", "רִבִּי", "זְעִירָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "מָנָא", "לֹא", "מִסְתַּבְּרָא", "בְּתוֹךְ", "שָׁלֹשׁ", "שֶׁאִם", "תֹּאבַד", "אַחַת", "מֵהֶן", "יִהְיוּ", "שָׁם", "שְׁתַּיִם.", "אָמַר", "לֵיהּ", "וְאוֹף", "אֲנָא", "סָבַר", "כֵּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution3.drop 4).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution3.drop 9).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «kahana-terumot-figs» then decide ((attribution3.drop 28).take 2 = ["כַּהֲנָא", "אָמַר"]) else
  if p = «rabbi-shimon-b-abba» then decide ((attribution3.drop 54).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution3.drop 57).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rav-zera» then decide ((attribution3.drop 70).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «mana-fig-mixture» then decide ((attribution3.drop 74).take 2 = ["רִבִּי", "מָנָא"]) else
  false

theorem nested_thresholds (s total : Nat) (hs : 0 < s) :
    (lifts «rabbi-eliezer-b-hyrcanus» s total →
     lifts «rabbi-yose-b-hameshullam» s total) ∧
    (lifts «rabbi-yose-b-hameshullam» s total →
     lifts «rabbi-yehoshua-b-hananyah» s total) := by
  rw [eliezer, yose, yehoshua]
  omega

theorem first_measurable_total (s total : Nat) :
    lifts «rabbi-yose-b-hameshullam» s total ↔
      100 * s + (s + 5) / 6 ≤ total := by
  rw [yose]
  omega

theorem distinguish_small_excess (s : Nat) :
    (∃ n, lifts «rabbi-yehoshua-b-hananyah» s n ∧
      ¬ lifts «rabbi-yose-b-hameshullam» s n) ↔ 6 < s := by
  simp only [yehoshua, yose]
  constructor
  · rintro ⟨n, h, no⟩
    omega
  · intro h
    exact ⟨100 * s + 1, by omega, by omega⟩

theorem distinguish_full_excess (s : Nat) :
    (∃ n, lifts «rabbi-yose-b-hameshullam» s n ∧
      ¬ lifts «rabbi-eliezer-b-hyrcanus» s n) ↔ 1 < s := by
  simp only [yose, eliezer]
  constructor
  · rintro ⟨n, h, no⟩
    omega
  · intro h
    exact ⟨101 * s - 1, by omega, by omega⟩

/-! ## The history of knowledge, Terumot 4:7:1,3 -/

inductive History
  | neverKnown | remembered | forgotten

/-- SOURCE: Kahana's interpretation. Keep it distinct from the preceding
reading that allows counting both colors even when the color is known.
Kahana has no patronymic here. The index uses a reading specific to this section.
MODELING: one fig among fifty black and fifty white. The question
concerns counting both colors, not eating the unaffected color alone. -/
def poolColors (p : Person) (h : History) : Prop :=
  (p = «rabbi-yehoshua-b-hananyah» ∧ h ≠ .remembered) ∨
  (p = «rabbi-akiva» ∧ h = .neverKnown)

theorem forgotten_iff (h : History) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «kahana-terumot-figs» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-zera» = true ∧
     participant «mana-fig-mixture» = true) ∧
    ((poolColors «rabbi-yehoshua-b-hananyah» h ∧ ¬ poolColors «rabbi-akiva» h) ↔
    h = .forgotten) := by
  refine ⟨by decide, ?_⟩
  have diff : «rabbi-yehoshua-b-hananyah» ≠ «rabbi-akiva» := by decide
  cases h <;> simp [poolColors, diff, Ne.symm diff]

def knowsNow : History → Bool
  | .remembered => true
  | _ => false

theorem memory_insufficient :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «kahana-terumot-figs» = true ∧
     participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rav-zera» = true ∧
     participant «mana-fig-mixture» = true) ∧
    (¬ ∃ rule : Bool → Prop, ∀ h, poolColors «rabbi-akiva» h ↔ rule (knowsNow h)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rule, fits⟩
  have yes := (fits .neverKnown).mp (Or.inr ⟨rfl, rfl⟩)
  have no := (fits .forgotten).mpr yes
  simp [poolColors, show «rabbi-akiva» ≠ «rabbi-yehoshua-b-hananyah» by decide] at no

/-! ## Separate witness, Maaser Sheni 3:6:6–7 -/

inductive Contents
  | wine | oil

inductive Timing
  | beforeSealing | afterSealing

/-- SOURCE: Rabbi Ḥiyya in Rabbi Yoḥanan's name dates designation
relative to sealing. Leave Ḥiyya's identity open. The following
anonymous teaching restricts this distinction to wine.
MODELING: one affected jar in a collection of equal jars. Use the
101 rule stated here independently of the rulings in Terumot.
Exclude lent vessels and subsequent reopening. -/
def jarLifts (authority : Person) (c : Contents) (t : Timing) (total : Nat) : Prop :=
  authority = «rabbi-yochanan-b-napacha» ∧ 101 ≤ total ∧
    (c = .oil ∨ t = .beforeSealing)

def separatePortions (c : Contents) (t : Timing) : Prop :=
  c = .wine ∧ t = .afterSealing

theorem timing_matters_iff (c : Contents) (total : Nat) :
    (jarLifts «rabbi-yochanan-b-napacha» c .beforeSealing total ∧
      ¬ jarLifts «rabbi-yochanan-b-napacha» c .afterSealing total) ↔
    c = .wine ∧ 101 ≤ total := by
  cases c <;> simp [jarLifts]

theorem no_count_suffices_iff (c : Contents) (t : Timing) :
    (∀ n, ¬ jarLifts «rabbi-yochanan-b-napacha» c t n) ↔ separatePortions c t := by
  constructor
  · intro h
    have fails := h 101
    cases c <;> cases t <;> simp [jarLifts, separatePortions] at *
  · rintro ⟨rfl, rfl⟩ n
    simp [jarLifts]

end Talmud.Terumot
