import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Lots

/-!
# From textual counts to court sizes (Sanhedrin 2a–3b)

Distinguish a tally of judges, an odd panel, and the number needed to
carry an ordinary majority. The numerical objection at 3b:15 is not a
voting rule for every court. No abstention or expansion of an existing
court is modeled here. The population tests hold all other conditions
fixed. The witnesses agree on the two population figures, but we do not
use the separate explanation in Jerusalem Sanhedrin 1:4:6.
-/
namespace Talmud.Courts
open Catalog

/-- The least odd panel above or at a proposed tally. -/
def oddPanel (tally : Nat) := 2 * (tally / 2) + 1

def cite0 : List String := ["שלשה", "מנלן", "דתנו", "רבנן", "(שמות", "כב,", "ז)", "ונקרב", "בעל", "הבית", "אל", "האלהים", "הרי", "כאן", "אחד", "(שמות", "כב,", "ח)", "עד", "האלהים", "יבא", "דבר", "שניהם", "הרי", "כאן", "שנים", "(שמות", "כב,", "ח)", "אשר", "ירשיעון", "אלהים", "הרי", "כאן", "שלשה", "דברי", "רבי", "יאשיה"]
def cite1 : List String := ["ר'", "יונתן", "אומר", "ראשון", "תחילה", "נאמר", "ואין", "דורשין", "תחילות", "אלא", "עד", "האלהים", "יבא", "דבר", "שניהם", "הרי", "כאן", "אחד", "אשר", "ירשיעון", "אלהים", "הרי", "כאן", "שנים", "ואין", "בית", "דין", "שקול", "מוסיפין", "עליהן", "עוד", "אחד", "הרי", "כאן", "שלשה"]
def cite2 : List String := ["תנו", "רבנן", "דיני", "ממונות", "בשלשה", "רבי", "אומר", "בחמשה", "כדי", "שיגמר", "הדין", "בשלשה", "אטו", "בתלתא", "מי", "לא", "גמר", "דינא", "בתרי", "הכי", "קאמר", "מפני", "שגמר", "דין", "בשלשה", "אלמא", "קסבר", "תלתא", "כי", "כתיבי", "בגמר", "דינא", "כתיבי"]
def cite3 : List String := ["מגדף", "בה", "רבי", "אבהו", "אלא", "מעתה", "תהא", "סנהדרי", "גדולה", "צריכה", "מאה", "וארבעים", "ואחד", "כדי", "שיגמר", "הדין", "בשבעים", "ואחד", "ותהא", "סנהדרי", "קטנה", "צריכה", "ארבעים", "וחמשה", "כדי", "שיגמר", "הדין", "בשלשה", "ועשרים"]
def cite4 : List String := ["סנהדרין", "גדולה", "היתה", "של", "שבעים", "ואחד", "וקטנה", "של", "עשרים", "ושלשה", "מנין", "לגדולה", "שהיא", "של", "שבעים", "ואחד", "שנאמר", "(במדבר", "יא,", "טז)", "אספה", "לי", "שבעים", "איש", "מזקני", "ישראל", "ומשה", "על", "גביהן", "ר'", "יהודה", "אומר", "שבעים"]
def cite5 : List String := ["משנה:", "סַנְהֶדְרִין", "גְּדוֹלָה", "הָיְתָה", "שֶׁל", "שִׁבְעִים", "וְאֶחָד", "וּקְטַנָּה", "שֶׁל", "עֶשְׂרִים", "וּשְׁלשָׁה.", "וּמְנַיִין", "לַגְּדוֹלָה", "שֶׁהִיא", "שֶׁל", "שִׁבְעִים", "וְאֶחָד.", "שֶׁנֶּאֱמַר", "אֶסְפָה", "לִּי", "שִׁבְעִים", "אִישׁ", "מִזִּקְנֵי", "יִשְׂרָאֵל", "וּמשֶׁה", "עַל", "גַּבֵּיהֶן", "הֲרֵי", "שִׁבְעִים", "וְאֶחָד.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "שִׁבְעִים.", "וּמְנַיִין", "לַקְּטַנָּה", "שֶׁהִיא", "שֶׁל", "עֶשְׂרִים", "וּשְׁלשָׁה.", "שֶׁנֶּאֱמַר", "וְשָׁפְטוּ", "הָעֵדָה", "וְהִצִּילוּ", "הָעֵדָה", "עֵדָה", "שׁוֹפֶטֶת", "וְעֵדָה", "מַצֶּלֶת", "הֲרֵי", "כָאן", "עֶשְׂרִים.", "וּמְנַיִין", "לָעֵדָה", "שֶׁהִיא", "עֲשָׂרָה.", "שֶׁנֶּאֱמַר", "עַד", "מָתַי", "לָעֵדָה", "הָרָעָה", "הַזֹּאת", "יָצְאוּ", "יְהוֹשֻׁעַ", "וְכָלֵב.", "וּמְנַיִין", "לְהָבִיא", "עוֹד", "שְׁלשָׁה.", "מִמַּשְׁמַע", "שֶׁנֶּאֱמַר", "לֹא", "תִהְיֶה", "אַחֲרֵי", "רַבִּים", "לְרָעוֹת", "שׁוֹמֵעַ", "אֲנִי", "שֶׁאָמַר", "הֱיֵה", "עִמָּהֶם", "לְטוֹבָה.", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "אַחֲרֵי", "רַבִּים", "לְהַטּוֹת.", "לֹא", "כְהַטָּיָי‍תְךָ", "לְטוֹבָה", "הַטָּיָי‍תְךָ", "לְרָעָה.", "הַטָּיָי‍תְךָ", "לְטוֹבָה", "עַל", "פִּי", "(עד)", "אֶחָד.", "הַטָּיָי‍תְךָ", "לְרָעָה", "עַל", "פִּי", "שְׁנַיִם", "וְאֵין", "בֵּית", "דִּין", "שָׁקוּל", "מוֹסִיפִין", "עֲלֵיהֶן", "עוֹד", "אֶחָד", "הֲרֵי", "כָאן", "עֶשְׂרִים", "וּשְׁלשָׁה.", "וְכַמָּה", "יְהֵא", "בָעִיר", "וּתְהֵא", "רְאוּיָה", "לְסַנְהֶדְרִין", "מֵאָה", "וְעֶשְׂרִים.", "רִבִּי", "נְחֶמְיָה", "אוֹמֵר", "מָאתַיִם", "וּשְׁלשִׁים", "כְּדֵי", "שָׂרֵי", "עֲשָׂרוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((cite0.drop 35).take 3 = ["דברי", "רבי", "יאשיה"]) else
  if p = «rabbi-yonatan» then decide ((cite1.drop 0).take 3 = ["ר'", "יונתן", "אומר"]) else
  if p = «rabi» then decide ((cite2.drop 5).take 3 = ["רבי", "אומר", "בחמשה"]) else
  if p = «rabbi-abahu» then decide ((cite3.drop 0).take 4 = ["מגדף", "בה", "רבי", "אבהו"]) else
  if p = «moses» then decide ((cite4.drop 26).take 3 = ["ומשה", "על", "גביהן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((cite4.drop 29).take 3 = ["ר'", "יהודה", "אומר"]) else
  if p = «joshua» then decide ((cite5.drop 62).take 2 = ["יָצְאוּ", "יְהוֹשֻׁעַ"]) else
  if p = «caleb» then decide ((cite5.drop 63).take 2 = ["יְהוֹשֻׁעַ", "וְכָלֵב."]) else
  false

private theorem minimal_odd_core (t n : Nat) :
    n = oddPanel t ↔ t ≤ n ∧ n % 2 = 1 ∧
      ∀ k, t ≤ k → k % 2 = 1 → n ≤ k := by
  unfold oddPanel
  constructor
  · intro hn
    refine ⟨by omega, by omega, ?_⟩
    intro k hk odd
    omega
  · rintro ⟨ge, odd, least⟩
    have := least (2 * (t / 2) + 1) (by omega) (by omega)
    omega

/-- SOURCE: 3b:2–5,17. For Rabbi Yoshiah the first occurrence in this
passage counts because of the choice of word. Do not generalize this
to all opening terms. Rabbi Yonatan counts two and adds a seat.
Rabbi's final derivation uses two pairs and adds a seat. -/

theorem minimal_odd (t n : Nat) :
    (participant «rabbi-yoshiah» = true ∧
     participant «rabbi-yonatan» = true) ∧
    (n = oddPanel t ↔ t ≤ n ∧ n % 2 = 1 ∧
      ∀ k, t ≤ k → k % 2 = 1 → n ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold oddPanel
  constructor
  · intro hn
    refine ⟨by omega, by omega, ?_⟩
    intro k hk odd
    omega
  · rintro ⟨ge, odd, least⟩
    have := least (2 * (t / 2) + 1) (by omega) (by omega)
    omega

/-- SOURCE: 3b:2–5,17. For Rabbi Yoshiah the first occurrence in this
passage counts because of the choice of word. Do not generalize this
to all opening terms. Rabbi Yonatan counts two and adds a seat.
Rabbi's final derivation uses two pairs and adds a seat. -/
def derivation (p : Person) (raw seats : Nat) : Prop :=
  (p = «rabbi-yoshiah» ∧ raw = 3 ∧ seats = raw) ∨
  (p = «rabbi-yonatan» ∧ raw = 2 ∧ seats = oddPanel raw) ∨
  (p = rabi ∧ raw = 2 + 2 ∧ seats = oddPanel raw)

theorem same_panel (a b x y : Nat) :
    (derivation «rabbi-yoshiah» a x ∧ derivation «rabbi-yonatan» b y) ↔
    (a = b + 1 ∧ b = 2 ∧ x = y ∧ y = 3) := by
  simp [derivation, «rabbi-yoshiah», «rabbi-yonatan», rabi, oddPanel]
  omega

/-- MODELING: floor(n/2)+1 is the smallest count strictly above half.
In the rejected explanation at 3b:14 the target is this count on an
odd panel. The unique panel is a consequence, not an extra premise. -/
def winning (n : Nat) := n / 2 + 1

private theorem least_majority_core (n votes : Nat) : winning n ≤ votes ↔ n < 2 * votes := by
  unfold winning
  omega

theorem least_majority (n votes : Nat) : (participant «rabi» = true) ∧
    (winning n ≤ votes ↔ n < 2 * votes) := by
  refine ⟨by decide, ?_⟩
  unfold winning
  omega

private theorem inverse_majority_core (target n : Nat) :
    (n % 2 = 1 ∧ winning n = target) ↔ n + 1 = 2 * target := by
  unfold winning
  omega

theorem inverse_majority (target n : Nat) :
    (participant «rabi» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((n % 2 = 1 ∧ winning n = target) ↔ n + 1 = 2 * target) := by
  refine ⟨by decide, ?_⟩
  unfold winning
  omega

def proposed (speaker : Person) (target size : Nat) : Prop :=
  speaker = rabi ∧ size % 2 = 1 ∧ winning size = target

/-- SOURCE: Rabbi Abbahu transfers the same reasoning to a larger court.
This is the consequence he challenges, not his own proposed panel. -/
def challenge (critic : Person) (original expanded : Nat) : Prop :=
  critic = «rabbi-abahu» ∧ proposed rabi original expanded ∧ original < expanded

theorem challenge_range (original expanded : Nat) :
    challenge «rabbi-abahu» original expanded ↔
    1 < original ∧ expanded + 1 = 2 * original := by
  simp only [challenge, proposed, true_and, inverse_majority_core]
  omega

theorem impossible_transfer (n : Nat) (h : 1 < n) :
    ¬ proposed rabi n n ∧ ∃ k, challenge «rabbi-abahu» n k ∧ ∀ j, challenge «rabbi-abahu» n j → j = k := by
  refine ⟨?_, 2*n-1, (challenge_range ..).mpr (by omega), ?_⟩
  · simp only [proposed, true_and, inverse_majority_core]
    omega
  · intro k hk
    rw [challenge_range] at hk
    omega

theorem abahu_panels (great lesser : Nat) :
    (challenge «rabbi-abahu» 71 great ∧ challenge «rabbi-abahu» 23 lesser) ↔
      great = 141 ∧ lesser = 45 := by
  rw [challenge_range, challenge_range]
  omega

private theorem five_two_ways_core (n : Nat) :
    (proposed rabi 3 n ↔ derivation rabi 4 n) ∧ (derivation rabi 4 n ↔ n = 5) := by
  simp only [proposed, true_and, inverse_majority_core]
  simp [derivation, rabi, «rabbi-yoshiah», «rabbi-yonatan», oddPanel]

/-! ## The two sizes of the Great Sanhedrin

SOURCE: 2a:13 and 17a:1–2. The Sages count Moses in addition to the
seventy elders. Rabbi Yehuda does not count the extra seat. The equation
uses the anonymous Babylonian lottery of 17a:5–6 as an explicit premise.
-/

theorem five_two_ways (n : Nat) :
    (participant «rabbi-abahu» = true) ∧
    ((proposed rabi 3 n ↔ derivation rabi 4 n) ∧ (derivation rabi 4 n ↔ n = 5)) := by
  refine ⟨by decide, ?_⟩
  simp only [proposed, true_and, inverse_majority_core]
  simp [derivation, rabi, «rabbi-yoshiah», «rabbi-yonatan», oddPanel]

/-! ## The two sizes of the Great Sanhedrin

SOURCE: 2a:13 and 17a:1–2. The Sages count Moses in addition to the
seventy elders. Rabbi Yehuda does not count the extra seat. The equation
uses the anonymous Babylonian lottery of 17a:5–6 as an explicit premise.
-/

def greatSeats (teacher : Option Person) (leader : Person) (elders seats : Nat) : Prop :=
  leader = moses ∧
   ((teacher = none ∧ seats = elders + 1) ∨
    (teacher = some Person.yehuda ∧ seats = elders))

private theorem after_draw_core (elders a b : Nat) (h : Lots.bavli moses 72 elders) :
    (greatSeats none moses elders a ∧ greatSeats (some Person.yehuda) moses elders b) ↔
    a = 71 ∧ b = 70 := by
  have he : elders = 70 := (Lots.bavli_total elders).mp h
  simp [greatSeats, he]

theorem after_draw (elders a b : Nat) (h : Lots.bavli moses 72 elders) :
    (participant «moses» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((greatSeats none moses elders a ∧ greatSeats (some Person.yehuda) moses elders b) ↔
    a = 71 ∧ b = 70) := by
  refine ⟨by decide, ?_⟩
  have he : elders = 70 := (Lots.bavli_total elders).mp h
  simp [greatSeats, he]

private theorem same_majority_core (elders a b : Nat) (h : Lots.bavli moses 72 elders)
    (ha : greatSeats none moses elders a) (hb : greatSeats (some Person.yehuda) moses elders b) :
    winning a = winning b ∧ (∃ k, b = k+k) ∧ ¬ (∃ k, a = k+k) := by
  obtain ⟨rfl,rfl⟩ := (after_draw_core elders a b h).mp ⟨ha,hb⟩
  exact ⟨rfl, ⟨35,rfl⟩, by rintro ⟨k,hk⟩; omega⟩

/-! ## The lesser court and the city

SOURCE: 2a:14–2b:2 and Jerusalem 1:4:1. Count the two excluded
spies exactly once, two congregations, then two more and round up to
an odd panel. Compare thresholds using complete groups of ten. -/

theorem same_majority (elders a b : Nat) (h : Lots.bavli moses 72 elders)
    (ha : greatSeats none moses elders a) (hb : greatSeats (some Person.yehuda) moses elders b) :
    (participant «moses» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (winning a = winning b ∧ (∃ k, b = k+k) ∧ ¬ (∃ k, a = k+k)) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨rfl,rfl⟩ := (after_draw_core elders a b h).mp ⟨ha,hb⟩
  exact ⟨rfl, ⟨35,rfl⟩, by rintro ⟨k,hk⟩; omega⟩

/-! ## The lesser court and the city

SOURCE: 2a:14–2b:2 and Jerusalem 1:4:1. Count the two excluded
spies exactly once, two congregations, then two more and round up to
an odd panel. Compare thresholds using complete groups of ten. -/
def congregation (excluded : List Person) (n : Nat) : Prop :=
  excluded.Perm [joshua, caleb] ∧ n + excluded.length = 12

def lesserSeats (n : Nat) := oddPanel (2*n + 2)

private theorem lesser_from_spies_core (ps : List Person) (n : Nat)
    (hp : ps.Perm [joshua, caleb]) :
    congregation ps n ↔ lesserSeats n = 23 := by
  have len : ps.length = 2 := hp.length_eq
  simp [congregation, hp, len, lesserSeats, oddPanel]
  omega

theorem lesser_from_spies (ps : List Person) (n : Nat)
    (hp : ps.Perm [joshua, caleb]) :
    (participant «joshua» = true ∧
     participant «caleb» = true) ∧
    (congregation ps n ↔ lesserSeats n = 23) := by
  refine ⟨by decide, ?_⟩
  have len : ps.length = 2 := hp.length_eq
  simp [congregation, hp, len, lesserSeats, oddPanel]
  omega

def eligible (speaker : Option Person) (population : Nat) : Prop :=
  match speaker with
  | none => 120 ≤ population
  | some p => p = «rabbi-nehemiyah» ∧ 23 ≤ population / 10

theorem population_gap (p : Nat) :
    (eligible none p ∧ ¬ eligible (some «rabbi-nehemiyah») p) ↔
      120 ≤ p ∧ p < 230 := by
  simp [eligible]
  omega

private theorem census_to_panel_core (n p : Nat) (h : congregation [joshua, caleb] n) :
    eligible (some «rabbi-nehemiyah») p ↔ 10 * lesserSeats n ≤ p := by
  rw [(lesser_from_spies_core _ n (List.Perm.refl _)).mp h]
  simp [eligible]
  omega

theorem census_to_panel (n p : Nat) (h : congregation [joshua, caleb] n) :
    (participant «joshua» = true ∧
     participant «caleb» = true) ∧
    (eligible (some «rabbi-nehemiyah») p ↔ 10 * lesserSeats n ≤ p) := by
  refine ⟨by decide, ?_⟩
  rw [(lesser_from_spies_core _ n (List.Perm.refl _)).mp h]
  simp [eligible]
  omega

end Talmud.Courts
