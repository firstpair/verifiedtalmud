import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.Deeds
open Catalog

/- SOURCE: Jerusalem Kiddushin 1:5:5,10. Separate a monetary
threshold from physical size. The value assigned to the pearl is
a model parameter. The example itself does not specify a price. -/
def threshold (authority : Person) (unit value : Nat) :=
  (authority = «rebbi-mana-b-tanhum» ∨ authority = «rabbi-yochanan-b-napacha») ∧
  unit ≤ value

def smallLot (reporter teacher : Person) (stalks : Nat) :=
  reporter = «rebbi-mattaniah» ∧ teacher = Person.akiva ∧ stalks = 1

def attribution6 : List String := ["וְלֹא", "כְרִבִּי", "לִיעֶזֶר.", "דְּרִבִּי", "לִיעֶזֶר", "אוֹמֵר.", "הִילּוּךְ", "קוֹנֶה.", "דְּתַנֵּי.", "הִילֵּךְ", "בְּשָׂדֶה", "לְאוֹרְכָּהּ", "וּלְרָחְבָּהּ", "קָנָה", "עַד", "מָקוֹם", "שֶׁהִילֵּךְ.", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "וַחֲכָמִים", "אוֹמְרִים.", "לֹא", "קָנָה", "עַד", "שֶׁיַּחֲזִיק.", "הַכֹּל", "מוֹדִין", "בְּמוֹכֵר", "שְׁבִיל", "לַחֲבֵירוֹ", "כֵּיוָן", "שֶׁהִילֵּךְ", "בּוֹ", "קְנָייוֹ.", "מַה", "טַעֲמָא.", "קוּם", "הִתְהַלֵּךְ", "בָּאָרֶץ", "וגו׳."]
def attribution7 : List String := ["בִּשְׁטָר.", "רִבִּי", "יִרְמְיָה", "סְבַר", "מֵימַר.", "בִּשְׁטָר", "עַל", "מְנָת", "שֶׁלֹּא", "לִיתֵּן", "כֶּסֶף.", "אֲבָל", "בִּשְׁטָר", "עַל", "מְנָת", "לִיתֵּן", "כֶּסֶף", "לֹא", "קָנָה", "עַד", "שֶׁיִּתֵּן", "כֶּסֶף.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה", "תְּרֵיהוֹן", "אָמְרִין.", "אֲפִילוּ", "לֹא", "נָתַן", "כֶּסֶף", "קָנָה.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵה.", "מָכַר", "לוֹ", "עֶשֶׂר", "שָׂדוֹת", "כְּאַחַת", "כֵּיוָן", "שֶׁהֶחֱזִיק", "בְּאַחַת", "מֵהֶן", "הֶחֱזִיק", "בְּכוּלָּם.", "אֲבָל", "אִם", "לֹא", "נָתַן", "לוֹ", "אֶלָּא", "דְמֵי", "אַחַת", "מֵהֶן", "אוֹ", "שֶׁלֹּא", "כָתַב", "לוֹ", "אוֹנוֹ", "אֶלָּא", "עַל", "אַחַת", "מֵהֶן", "לֹא", "קָנָה", "אֶלָּא", "אוֹתָהּ", "שֶׁמָּכַר", "לוֹ", "בִּלְבַד.", "וְכִי", "יֵשׁ", "אוֹנֵי", "בְּלֹא", "כֶסֶף.", "אִין", "תֵּימַר.", "בְּשֶׁנָּתַן", "לוֹ", "דְמֵי", "כוּלָּם", "אֲנָן", "קַיָימִין.", "לֹא", "אָמַר", "אֶלָּא.", "דְּמֵי", "אֶחָד", "מֵהֶן.", "אֶלָּא", "אוֹ", "הָדָא", "אוֹ", "הָדָא."]
def attribution8 : List String := ["בְּכֶסֶף.", "רִבִּי", "בָּא", "סְבַר", "מֵימַר.", "בְּכֶסֶף", "עַל", "מְנָת", "שֶׁלֹּא", "יִכְתּוֹב", "אוֹנֵי.", "אֲבָל", "בְּכֶסֶף", "עַל", "מְנָת", "לִכְתוֹב", "לוֹ", "אוֹנֵי", "לֹא", "קָנָה", "עַד", "שָׁעָה", "שֶׁיִּכְתּוֹב", "אוֹנֵי.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "יוֹסֵי", "פְלִיגִין.", "אַתְיָיא", "דְּרִבִּי", "בָּא", "כִּשְׁמוּאֵל", "וּדְרַב", "הוּנָא", "כְּרִבִּי", "יוֹחָנָן.", "דְּרִבִּי", "בָּא", "כִּשְׁמוּאֵל.", "שְׁמוּאֵל", "שָׁאַל", "לְרַב", "חוּנָה.", "שׁוֹחֵט", "וְנִתְעַסֵּק", "בַּקֳּדָשִׁים.", "אָמַר", "לֵיהּ.", "לִרְצוֹנְכֶם.", "פְּרָט", "לְמִתְעַסֵּק.", "כָּתַב", "מַתָּנָה", "בִּלְשׁוֹן", "קִנְיָין.", "אֲמַר", "לֵיהּ.", "אַרְכְּבֵיהּ", "אַתְּרֵי", "רִיכְשֵׁי.", "אָמְרָהּ", "רִבִּי", "בָּא", "וְלֹא", "קִיבְּלָהּ", "שְׁמוּאֵל.", "מָהוּ", "אַרְכְּבֵיהּ", "עַל", "תְּרֵין", "רִיכְשֵׁי", "בַּרְקֵי.", "סָבְרִין", "מֵימַר.", "מַיְיתֵי", "תְּרֵין", "סוּסְוָון", "שַׁטְיֵי", "וּמְרַכְּבִין", "לֵיהּ", "עַל", "תְּרֵיהוֹן", "וְהַהוּא", "אֲזִיל", "בְּדָא", "וְהַהֵין", "אֲזַל", "בְּדָא", "לֹא", "אַשְׁכָּח", "גַּבֵּי", "כְּלוּם.", "אָמַר", "רִבִּי", "יוֹסֵי", "מַמְלְחָיָיא.", "יִיפֶּה", "כוֹחוֹ", "בִּשְׁנֵי", "דְבָרִים.", "שֶׁיֵּשׁ", "שִׁיעְבּוּד", "לִמְכִירָה", "וְאֵין", "שִׁיעְבּוּד", "לְמַתָּנָה.", "שֶׁהַמּוֹכֵר", "לֹא", "מָכַר", "אֶת", "הַכֹּל", "וְהַנּוֹתֵן", "מַתָּנָה", "נָתַן", "אֶת", "הַכֹּל.", "וּדְרַב", "חוּנָה", "כְּרִבִּי", "יוֹחָנָן.", "חַד", "בַּר", "נַשׁ", "מִי", "דְמִיךְ", "אָמַר.", "יִנָּתְנוּ", "כָּל", "נְכָסַיי", "לִפְלוֹנִי.", "חָזַר", "וְאָמַר.", "כִּתְבוּ", "וּתְנוּ.", "רִבִּי", "לָעְזָר", "וְרִבִּי", "שִׁמְעוֹן", "בַּר", "יָקִים", "אַעֲלוֹן", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "אָמַר.", "אִם", "אָמַר.", "לִזְכוּתוֹ.", "דִּבְרֵי", "הַכֹּל", "זָכָה.", "וְאִם", "לְזַכּוֹתוֹ", "בִּכְתָב.", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁאֵין", "אָדָם", "זוֹכֶה", "בִּכְתָב", "לְאַחַר", "מִיתָה.", "מִי", "מוֹדִיעַ.", "אֶת", "רְבוּ.", "תִּיפְתָּר", "שֶׁהָיוּ", "שָׁם", "עֵדִים", "יוֹדְעִים.", "הַגַּע", "עַצְמָךְ", "שֶׁאֵין", "שָׁם", "עֵדִים", "יוֹדְעִין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "לְעוֹלָם", "הַשָּׂדֶה", "בְחֶזְקַת", "בְּעָלֶיהָ", "וּמוֹצִיא", "מֵחֲבֵירוֹ", "עָלָיו", "הָרְאָיָיה."]

def participant (p : Person) : Bool :=
  if p = «abraham» then decide ((attribution6.drop 37).take 3 = ["קוּם", "הִתְהַלֵּךְ", "בָּאָרֶץ"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 24).take 3 = ["וְרִבִּי", "יוֹסֵה", "תְּרֵיהוֹן"]) else
  if p = «shmuel-(amora)» then decide ((attribution8.drop 40).take 2 = ["שְׁמוּאֵל", "שָׁאַל"]) else
  if p = «rav-huna» then decide ((attribution8.drop 42).take 2 = ["לְרַב", "חוּנָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution8.drop 135).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rebbi-simeon-b-yaqim» then decide ((attribution8.drop 137).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בַּר", "יָקִים"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution8.drop 143).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן."]) else
  false

def yose8 (p : Person) : Bool := decide (p = «rabbi-yose-b-zevida» ∧ (attribution8.drop 26).take 3 = ["וְרִבִּי", "יוֹסֵי", "פְלִיגִין."])

theorem hidden_value (stalks unit soil pearl : Nat)
    (h : smallLot «rebbi-mattaniah» Person.akiva stalks) :
    (stalks = 1 ∧ ¬ threshold «rebbi-mana-b-tanhum» unit soil ∧
      threshold «rabbi-yochanan-b-napacha» unit (soil+pearl)) ↔
    soil < unit ∧ unit - soil ≤ pearl := by
  simp [threshold,h.2]
  omega

theorem area_insufficient (unit : Nat) (h : 0 < unit) :
    ¬ ∃ predict : Nat → Prop, ∀ stalks value,
      smallLot «rebbi-mattaniah» Person.akiva stalks →
      (predict stalks ↔ threshold «rabbi-yochanan-b-napacha» unit value) := by
  rintro ⟨f,k⟩
  have a := k 1 0 ⟨rfl,rfl,rfl⟩
  have b := k 1 unit ⟨rfl,rfl,rfl⟩
  exact (Nat.not_le_of_lt h) (a.mp (b.mpr ⟨Or.inr rfl,Nat.le_refl _⟩)).2

/- 1:5:6. Limit the comparison to walking alone and a point
on the route actually traversed. A path is sold as a path. -/
def reached (authority : Option Person) (path : Bool) (walked point : Nat) :=
  0 < point ∧ point ≤ walked ∧ (path = true ∨ authority = some Person.eliezer)

theorem walking_gap (path : Bool) (walked point : Nat) :
    (participant «abraham» = true) ∧
    ((reached (some Person.eliezer) path walked point ∧ ¬ reached none path walked point)
    ↔ path = false ∧ 0 < point ∧ point ≤ walked) := by
  refine ⟨by decide, ?_⟩
  cases path <;> simp [reached] <;> grind

theorem path_agreement (walked : Nat) :
    (participant «abraham» = true) ∧
    ((∀ point, reached (some Person.eliezer) true walked point ↔ reached none true walked point) ∧
    ((∀ point, reached (some Person.eliezer) false walked point ↔
      reached none false walked point) ↔ walked = 0)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · simp [reached]
  · constructor
    · intro h
      have v := h 1
      simp [reached] at v
      omega
    · intro k point
      simp [reached,k]
      omega

/- 1:5:7–8. An effective deed and payment are separate predicates.
First test delivery of a deed with payment outstanding. Next test
payment pending a planned deed. The latter opposition is conditional
on reading "disagree" as allowing immediate acquisition. -/
def throughDeed (speaker : Person) (owed paid : Bool) :=
  (speaker = «rabbi-yirmeyah» ∧ (owed = true → paid = true)) ∨ speaker = «rabbi-yonah»

def throughMoney (speaker : Person) (planned written : Bool) :=
  (speaker = «rabbi-abba» ∧ (planned = true → written = true)) ∨ speaker = «rabbi-yonah»

theorem unpaid (owed paid : Bool) :
    (participant «rabbi-yose-b-zevida» = true) ∧
    ((throughDeed «rabbi-yonah» owed paid ∧ ¬ throughDeed «rabbi-yirmeyah» owed paid) ↔
    owed = true ∧ paid = false) := by
  refine ⟨by decide, ?_⟩
  cases owed <;> cases paid <;> unfold throughDeed <;> decide

theorem unwritten (planned written : Bool) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     yose8 «rabbi-yose-b-zevida» = true) ∧
    ((throughMoney «rabbi-yonah» planned written ∧ ¬ throughMoney «rabbi-abba» planned written)
    ↔ planned = true ∧ written = false) := by
  refine ⟨by decide, ?_⟩
  cases planned <;> cases written <;> unfold throughMoney <;> decide

/-- Hypothetical transaction with both actions contemplated.
The stricter tests are applied jointly for comparison only. -/
theorem reciprocal (paid written : Bool) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((((written = true ∧ throughDeed «rabbi-yonah» true paid) ∨
      (paid = true ∧ throughMoney «rabbi-yonah» true written)) ∧
    ¬ ((written = true ∧ throughDeed «rabbi-yirmeyah» true paid) ∨
      (paid = true ∧ throughMoney «rabbi-abba» true written))) ↔ paid ≠ written) := by
  refine ⟨by decide, ?_⟩
  cases paid <;> cases written <;> unfold throughDeed throughMoney <;> decide

/- 1:5:8. Yose of Mamelia interprets the two horses as combining
title protection with the scope of a gift. Test these two features,
not the validity of all hybrid documents. -/
inductive Instrument where | sale | gift | mixed
  deriving DecidableEq
open Instrument

def features (reader : Person) (kind : Instrument) (warranty whole : Bool) :=
  reader = «rebbi-yose-from-mamelia» ∧
  (warranty = true ↔ kind ≠ gift) ∧ (whole = true ↔ kind ≠ sale)

theorem combined (k : Instrument) (a b : Bool)
    (h : features «rebbi-yose-from-mamelia» k a b) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     yose8 «rabbi-yose-b-zevida» = true) ∧
    ((a = true ∧ b = true ↔ k = mixed) ∧ (a = true ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  rw [h.2.1,h.2.2]
  cases k <;> simp

theorem identify (x y : Instrument) (a b : Bool)
    (h : features «rebbi-yose-from-mamelia» x a b)
    (k : features «rebbi-yose-from-mamelia» y a b) : (participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     yose8 «rabbi-yose-b-zevida» = true) ∧
    (x = y) := by
  refine ⟨by decide, ?_⟩
  have w := h.2.1.symm.trans k.2.1
  have v := h.2.2.symm.trans k.2.2
  cases x <;> cases y <;> simp_all

/- The same request to write may serve as documentation or be
a condition of the transfer. Only a posthumous deed is at issue. -/
def deathbed (speaker : Person) (writingRequired effective : Bool) :=
  speaker = «rabbi-yochanan-b-napacha» ∧ (effective = true ↔ writingRequired = false)

theorem instruction_insufficient :
    (participant «shmuel-(amora)» = true ∧
     participant «rav-huna» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rebbi-simeon-b-yaqim» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     yose8 «rabbi-yose-b-zevida» = true) ∧
    (∀ result, ∃ required, deathbed «rabbi-yochanan-b-napacha» required result) := by
  refine ⟨by decide, ?_⟩
  intro result
  exact ⟨!result,by cases result <;> simp [deathbed]⟩

end Talmud.Deeds
