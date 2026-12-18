import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FirstFruitProcession
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Bikkurim 3:1 and 3:3.
At designation use implications only. The discussion does not say
that naming by itself suffices for every subsequent consequence. -/

structure Fruit where
  before : Prop
  pickedName : Prop
  holy : Prop
  affectsMixture : Prop
  fifth : Prop

def rule (p : Person) (f : Fruit) : Prop :=
  p = «shimon-bar-yochai» ∧
  (¬ f.pickedName → ¬ f.holy ∧ ¬ f.affectsMixture ∧ ¬ f.fifth)

def attribution8 : List String := ["עַד", "כַּמָּה", "אָדָם", "צָרִיךְ", "לַעֲמוֹד", "מִפְּנֵי", "זָקֵן.", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "פַּעֲמַיִים", "בַּיּוֹם.", "רִבִּי", "לָעְזָר", "אָמַר", "פַּעַם", "אַחַת", "בַּיּוֹם.", "לֹא", "כֵן", "תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר", "אוֹמֵר.", "מְנַיִין", "לַזָּקֵן", "שֶׁלֹּא", "יַטְרִיחַ.", "תַּלמוּד", "לוֹמַר", "זָקֵן", "וְיָרֵאתָ", "מֵאֱלֹהֶיךָ", "אֲנִי", "יי.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "נִיחָא.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "לָעְזָר", "לֹא", "יָקוֹם", "כָּל", "עִיקָּר.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "דְּלָא", "יֵיחְמֵי", "סִיַיעְתָּא", "דְסַבִּין", "וְעָבַר", "קוֹמֵיהוֹן", "בְּגִין", "דִּיקוּמוֹן", "לוֹן", "מִן", "קוֹמוֹי.", "כְּשֵׁם", "שֶׁהֵן", "חֲלוּקִין", "כָּאן", "כָּךְ", "הֵן", "חֲלוּקִין", "בִּשְׁאִילַת", "שָׁלוֹם."]
def attribution9 : List String := ["רִבִּי", "חִזְקִיָּה", "רִבִּי", "חֲנִינָה", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "אֶבְדּוּמָא", "דְמִן", "חֵיפָה.", "לְזָקֵן", "אַרְבַּע", "אַמּוֹת", "עָבַר", "יֵשֵׁב", "לוֹ.", "כֹּהֵן", "גָּדוֹל", "מִשֶּׁהוּא", "רוֹאֵהוּ", "וְעַד", "שֶׁהוּא", "נִכְסֶה", "מִמֶּנּוּ.", "מַה", "טַעֲמָא", "וְהָיָה", "כְּצֵאת", "מֹשֶׁה", "הָאֹהֱלָה", "יָקוּמוּ", "כָּל", "הָעָם", "וגו׳.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר", "לִשְׁבָח", "וְחַד", "אָמַר", "לִגְנַּאי.", "מָאן", "דְּאָמַר", "לִשְׁבָח.", "מֵיחְמֵי", "צַדִּיקָא", "וּמְזַכֵּי.", "וּמָאן", "דְּאָמַר", "לִגְנַאי.", "חֲזִי", "שֻׁקֵּי", "חֲזִי", "כָּרְעִין", "אֲכִיל", "מִן", "יְהוּדַאי", "שָׁתֵי", "מִן", "יְהוּדַאי.", "כָּל", "מִדְּלֵיהּ", "מִן", "יְהוּדַאי."]
def attribution19 : List String := ["רִבִּי", "אִמִּי", "שָׁאַל", "לְרִבִּי", "סִימוֹן.", "שָׁמַעְתָּ", "שֶׁמְמַנִּין", "זְקֵינִים", "בְּחוּצָה", "לָאָרֶץ.", "אָמַר", "לֵיהּ.", "שָׁמַעְתִּי", "שֶׁאֵין", "מְמַנִּין", "זְקֵינִים", "בְּחוּצָה", "לָאָרֶץ.", "אָמַר", "רִבִּי", "לֵוִי", "וְלֹא", "מִקְרָא", "מָלֵא", "הוּא.", "בֶּן", "אָדָם", "בֵּית", "יִשְׂרָאֵל", "יוֹשְׁבִים", "עַל", "אַדְמָתָם.", "הָא", "כָּל", "יְשִׁיבָה", "שֶׁלָּךְ", "לֹא", "יְהֵא", "אֶלָּא", "עַל", "אַדְמָתָךְ.", "רַבָּנִין", "דְּקַיְסָרִין", "אָמְרִין", "מְמַנִּין", "זְקֵינִים", "בְּחוּצָה", "לָאָרֶץ", "עַל", "מְנָת", "לַחֲזוֹר.", "רִבִּי", "יִצְחָק", "בַּר", "נַחְמָּן", "הֲוָה", "בְּעַזָּה", "וּמְנוּנֵיהּ", "עַל", "מְנַת", "לַחֲזוֹר.", "רִבִּי", "זְמִינָא", "הֲוָה", "בְּצוֹר", "וּמְנוּנֵיהּ", "עַל", "מְנָת", "לַחֲזוֹר.", "אוֹף", "רִבִּי", "יוֹנָה", "הֲוָה", "בְּפִיתְקָה", "וְלָא", "קְבִיל", "עֲלוֹיי", "מִתְמַנִּיָּה.", "אָמַר", "עַד", "זְמָן", "דְּמִיתְמַנֵּי", "רִבִּי", "וּמִינָּה", "רִבִּי.", "אָמַר", "רִבִּי", "חָמָא.", "יְהוּדָה", "בֶּן", "טִיטֻס", "הֲוָה", "בְּרוֹמֵי", "וּמְנוּנֵיהּ", "עַל", "מְנָת", "דְּיַחֲזוֹר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((attribution8.drop 7).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution8.drop 24).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "אֶלְעָזָר"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution8.drop 53).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution9.drop 0).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «moses» then decide ((attribution9.drop 29).take 2 = ["כְּצֵאת", "מֹשֶׁה"]) else
  if p = «rabbi-ammi» then decide ((attribution19.drop 0).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «rabbi-levi» then decide ((attribution19.drop 19).take 2 = ["רִבִּי", "לֵוִי"]) else
  if p = «ezekiel» then decide ((attribution19.drop 25).take 4 = ["בֶּן", "אָדָם", "בֵּית", "יִשְׂרָאֵל"]) else
  if p = «rabbi-yonah» then decide ((attribution19.drop 70).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «hama-ordination-rome» then decide ((attribution19.drop 86).take 2 = ["רִבִּי", "חָמָא."]) else
  false

theorem evidence_of_naming (f : Fruit) (h : rule «shimon-bar-yochai» f)
    (e : f.holy ∨ f.affectsMixture ∨ f.fifth) : f.pickedName := by
  unfold rule at h
  grind

theorem declarations_alone :
    (∃ f, rule «shimon-bar-yochai» f ∧ f.before ∧ ¬ f.holy) ∧
    (∃ f, rule «shimon-bar-yochai» f ∧ f.before ∧ f.pickedName ∧ ¬ f.fifth) := by
  exact ⟨⟨⟨True,False,False,False,False⟩,by simp [rule]⟩,
    ⟨⟨True,True,True,False,False⟩,by simp [rule]⟩⟩

/-! SOURCE: 3:3:8–9. Count opportunities for one elder and one
person in a day, each otherwise eligible. -/
def due (p : Person) (n : Nat) : Nat :=
  min n (if p = «rabbi-yochanan-b-napacha» then 2
         else if p = «rabbi-elazar-b-pedat» then 1 else 0)

theorem extra_rising (n : Nat) :
    (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    (due «rabbi-yochanan-b-napacha» n =
      due «rabbi-elazar-b-pedat» n + (if 2 ≤ n then 1 else 0)) := by
  refine ⟨by decide, ?_⟩
  simp [due, «rabbi-yochanan-b-napacha», «rabbi-elazar-b-pedat»]
  split <;> omega

theorem daily_reset (a b : Nat) :
    (participant «rabbi-shimon-b-abba» = true ∧
     participant «rabbi-shimon-b-elazar» = true ∧
     participant «rabbi-yaakov-b-acha» = true) ∧
    ((due «rabbi-elazar-b-pedat» a + due «rabbi-elazar-b-pedat» b >
     due «rabbi-elazar-b-pedat» (a+b)) ↔ 0 < a ∧ 0 < b) := by
  refine ⟨by decide, ?_⟩
  simp [due, «rabbi-yochanan-b-napacha», «rabbi-elazar-b-pedat»]
  omega

inductive Rank where
  | elder | highPriest

def standing (reporter source : Person) (r : Rank) (visible passed : Prop) (d : Nat) : Prop :=
  reporter = «rebbi-hananiah-b-rebbi-abbahu» ∧ source = «rebbi-eudaimon-from-haifa» ∧
    visible ∧ match r with
    | .elder => ¬ passed ∧ d ≤ 4
    | .highPriest => True

theorem different_durations (v p : Prop) (d : Nat) :
    (participant «rabbi-hizkiyah» = true ∧
     participant «moses» = true) ∧
    ((standing «rebbi-hananiah-b-rebbi-abbahu» «rebbi-eudaimon-from-haifa» .highPriest v p d ∧
     ¬ standing «rebbi-hananiah-b-rebbi-abbahu» «rebbi-eudaimon-from-haifa» .elder v p d) ↔
    v ∧ (p ∨ 4 < d)) := by
  refine ⟨by decide, ?_⟩
  simp [standing]
  grind

theorem distance_inadequate :
    (participant «rabbi-hizkiyah» = true ∧
     participant «moses» = true) ∧
    (¬ ∃ f : Nat → Prop, ∀ p d,
      standing «rebbi-hananiah-b-rebbi-abbahu» «rebbi-eudaimon-from-haifa» .elder True p d ↔ f d) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  have a := h False 2
  have b := h True 2
  simp [standing] at a b
  exact b a

/-! DISPUTE: 3:3:19. A condition on an appointment is distinct
from the later performance of that condition. -/
inductive Place where
  | gaza | tyre | rome
  deriving DecidableEq

def report (candidate : Person) (site : Place) (stipulated : Prop) : Prop :=
  stipulated ∧
  ((candidate = «rabbi-yitzhak-b-nahman» ∧ site = .gaza) ∨
   (candidate = «rebbi-zemina» ∧ site = .tyre) ∨
   (candidate = «rebbi-judah-b-titus» ∧ site = .rome))

def passes (p : Option Person) (abroad condition : Prop) : Prop :=
  ¬ abroad ∨ (p = none ∧ condition)

theorem reported_exception (p : Person) (s : Place) (c : Prop) (h : report p s c) :
    (participant «rabbi-ammi» = true ∧
     participant «rabbi-levi» = true ∧
     participant «ezekiel» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «hama-ordination-rome» = true) ∧
    ((p = «rabbi-yitzhak-b-nahman» ∨ p = «rebbi-zemina» ∨ p = «rebbi-judah-b-titus») ∧
     passes none True c ∧ ¬ passes (some «rabbi-simon») True c) := by
  refine ⟨by decide, ?_⟩
  refine ⟨?_, .inr ⟨rfl,h.1⟩, by simp [passes]⟩
  rcases h.2 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e]

theorem site_identifies (s : Place) (p q : Person) (c d : Prop)
    (a : report p s c) (b : report q s d) :
    (participant «rabbi-ammi» = true ∧
     participant «rabbi-levi» = true ∧
     participant «ezekiel» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «hama-ordination-rome» = true) ∧
    (p = q ∧ (s = .gaza → p = «rabbi-yitzhak-b-nahman») ∧
    (s = .tyre → p = «rebbi-zemina») ∧ (s = .rome → p = «rebbi-judah-b-titus»)) := by
  refine ⟨by decide, ?_⟩
  unfold report at *
  grind

theorem policy_gap (abroad condition : Prop) :
    (participant «rabbi-ammi» = true ∧
     participant «rabbi-levi» = true ∧
     participant «ezekiel» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «hama-ordination-rome» = true) ∧
    ((passes none abroad condition ∧ ¬ passes (some «rabbi-simon») abroad condition) ↔
    abroad ∧ condition) := by
  refine ⟨by decide, ?_⟩
  simp [passes]
  grind

/-! 3:5:1–2. Compare the two explanations only on Ammon and Moab,
where both explicitly state an answer. -/
inductive Account where
  | yose | mana

def amMo (a : Account) (p : Person) : Prop :=
  a = .yose ∧ p = «rabbi-shimon-b-nannas»

theorem account_sensitive (p : Person)
    (named : p = «rabbi-shimon-b-nannas» ∨ p = «rabbi-akiva») :
    ((amMo .yose p ↔ amMo .mana p) ↔ p = «rabbi-akiva») := by
  rcases named with rfl | rfl <;> simp [amMo,«rabbi-shimon-b-nannas»,«rabbi-akiva»]

end Talmud.FirstFruitProcession
