import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ChangingOffice
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Horayot 3:2:1–8,13. Distinguish status at
discovery, the count of affected acts, and the force of a doubt.
Do not derive a general law about how many offerings must be brought. -/

inductive Position where | ordinary | timed
  deriving DecidableEq

def authority : Position → Option Person
  | .ordinary => none
  | .timed => some «shimon-bar-yochai»

/-- A single act before appointment, with no subsequent removal. -/
def liable (v : Position) (appointed learned : Nat) :=
  v = .ordinary ∨ learned < appointed

def attribution1 : List String := ["משנה:", "חָטְאוּ", "עַד", "שֶׁלֹּא", "נִתְמַנּוּ", "וְאַחַר", "כָּךְ", "נִתְמַנּוּ", "הֲרֵי", "אֵילּוּ", "כַהֶדְיוֹט.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר", "אִם", "נוֹדַע", "לָהֶם", "עַד", "שֶׁלֹּא", "נִתְמַנּוּ", "חַיָיבִין", "וּמִשֶּׁנִּתְמַנּוּ", "פְּטוּרִין.", "וְאֵי", "זֶה", "הוּא", "הַנָּשִׂיא", "זֶה", "הַמֶּלֶךְ", "שֶׁנֶּאֱמַר", "וְעָשָׂה", "אַחַת", "מִכָּל", "מִצְוֹת", "יי", "אֱלֹהָיו", "נָשִׂיא", "שֶׁאֵין", "עַל", "גַּבָּיו", "אֶלָּא", "ה׳", "אֱלֹהָיו.", "וְאֵי", "זֶה", "הוּא", "הַמָּשִׁיחַ", "זֶה", "הַמָּשׁוּחַ", "בַּשֶּׁמֶן", "הַמִּשְׁחָה", "וְלֹא", "הַמְרוּבֶּה", "בִבְגָדִים.", "אֵין", "בֵּין", "כֹּהֵן", "הַמָּשׁוּחַ", "בְּשֶׁמֶן", "הַמִּשְׁחָה", "לִמְרוּבֵּה", "בְגָדִים", "אֶלָּא", "פַר", "הַבָּא", "עַל", "כָּל", "הַמִּצְוֹת.", "וְאֵין", "בֵּין", "כֹּהֵן", "מְשַׁמֵּשׁ", "לְכֹהֵן", "שֶׁעָבַר", "אֶלָּא", "פַּר", "יוֹם", "הַכִּיפּוּרִים", "וַעֲשִׂירִית", "הָאֵיפָה.", "זֶה", "וָזֶה", "שָׁוִוין", "בַּעֲבוֹדַת", "יוֹם", "הַכִּיפּוּרִים", "וּמְצוּוִּין", "עַל", "הַבְּתוּלָה", "וַאֲסוּרִין", "עַל", "הָאַלְמָנָה", "וְאֵינָן", "מִיטַּמְּאִין", "בִּקְרוֹבֵיהֶן", "וְלֹא", "פוֹרְעִין", "וְלֹא", "פוֹרְמִין", "וּמַחֲזִירִין", "אֶת", "הָרוֹצֵחַ:"]
def attribution6 : List String := ["אָכַל", "חֲמִשָּׁה", "זֵיתִים", "וְנִתְוַודָּע", "לוֹ", "בְסָפֵק", "כָּל", "אֶחָד", "וְאֶחָד.", "וְאַחַר", "כָּךְ", "נִתְוַודָּע", "לוֹ", "בֵית", "דִּין.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "יְדִיעַת", "סְפֵיקוֹ", "קוֹבְעַתּוּ", "לְחַטָּאוֹ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אֵין", "יְדִיעַת", "סְפֵיקוֹ", "קוֹבְעַתּוּ", "לְחַטָּאוֹ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "מוֹדֶה", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּכֹהֵן", "מָשִׁיחַ", "שֶׁאֵין", "יְדִיעַת", "סְפֵיקוֹ", "קוֹבְעַתּוּ", "לְחַטָּאוֹ.", "וּמָה", "טַעֲם.", "כַּחַטָּאת", "כָּאָשָׁם.", "אֵת", "שֶׁהוּא", "מֵבִיא", "אָשָׁם", "תָּלוּי", "סְפֵיקוֹ", "קוֹבְעַתּוּ", "לְחַטָּאוֹ.", "וְאֶת", "שֶׁאֵינוֹ", "מֵבִיא", "אָשָׁם", "תָּלוּי", "אֵין", "יְדִיעַת", "סְפֵיקוֹ", "קוֹבְעַתּוּ", "לְחַטָּאוֹ."]
def attribution13 : List String := ["אָכַל", "כְּזַיִת", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "וּכְזַיִת", "מִשֶּׁנִּתְמַנֶּה", "וּכְזַיִת", "מִשֶּׁעָבַר.", "עַל", "דַּעְתּוֹן", "דַּחֲבֵרַיָיא", "דִּינוּן", "אָמְרִין.", "מִשֵּׁם", "שֶׂהַגְּדוּלָּה", "מְכַפֶּרֶת.", "כִּיפְּרָה", "גְּדוּלָּה", "עַל", "הָרִאשׁוֹן", "וְחַיָיב", "עַל", "הַשֵּׁינִי", "וְעַל", "הַשְּׁלִישִׁי.", "עַל", "דַּעְתֵּיהּ", "דְרִבִּי", "יוֹסֵי", "דּוּ", "אָמַר.", "אֵין", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁויִן.", "חַיָיב", "עַל", "הָרִאשׁוֹן", "וְעַל", "הַשֵּׁינִי", "וּפָטוּר", "עַל", "הַשְּׁלִישִׁי.", "אָכַל", "כְּזַיִת.", "סָפֵק", "עַד", "שֶׁלֹּא", "נִתְמַנֶּה", "סָפֵק", "מִשֶּׁנִּתְמַנֶּה.", "סָפֵק", "עַד", "שֶׁלֹּא", "נִתְגַּיֵיר", "סָפֵק", "מִשֶּׁנִּתְגַּיֵיר.", "סָפֵק", "עַד", "שֶׁלֹּא", "הֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת", "סָפֵק", "מִשֶּׁהֵבִיא", "שְׁתֵּי", "שְׂעָרוֹת.", "מֵבִיא", "אָשָׁם", "תָּלוּי."]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution1.drop 11).take 3 = ["רִבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution6.drop 32).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((attribution6.drop 37).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution13.drop 28).take 2 = ["דְרִבִּי", "יוֹסֵי"]) else
  false

theorem knowledge_boundary (v : Position) (h : authority v = some «shimon-bar-yochai»)
    (appointed learned : Nat) (distinct : appointed ≠ learned) :
    (liable .ordinary appointed learned ∧ ¬ liable v appointed learned) ↔
    appointed < learned := by
  cases v <;> simp [authority,liable] at *
  omega

theorem disclosure_order (v : Position) (h : authority v = some «shimon-bar-yochai»)
    (early late : Nat) :
    (∃ ap, ap ≠ late ∧ liable v ap early ∧ ¬ liable v ap late) ↔ early+1 < late := by
  cases v <;> simp [authority] at h
  unfold liable
  constructor
  · rintro ⟨ap,_,k,_⟩
    simp at k
    omega
  · intro h
    exact ⟨early+1,by omega,Or.inr (by omega),by simp; omega⟩

/-- 3:2:13 gives the two explanations' verdicts on a triple
(before appointment, in office, after removal). A subset below
represents which entries an observer sees, not a different case. -/
inductive Reason where | officeAtones | unequalStatus

def counted (v : Reason) (first middle last : Nat) :=
  match v with
  | .officeAtones => middle + last
  | .unequalStatus => first + middle

theorem totals_conceal (pre during post : Nat) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (counted .officeAtones pre during post = counted .unequalStatus pre during post ↔
    pre = post) := by
  refine ⟨by decide, ?_⟩
  simp [counted]
  omega

theorem single_place (a b c : Nat) (one : a+b+c = 1) :
    (participant «rabbi-yose-b-zevida» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    ((counted .officeAtones a b c = counted .unequalStatus a b c) ↔ b = 1) := by
  refine ⟨by decide, ?_⟩
  rw [(totals_conceal a b c).2]
  omega

/-- 3:2:5–8. The partial-atonement principle is tested only where
the final discovery carries no independent offering. -/
inductive View where | whole | portion
  deriving DecidableEq

def sage : View → Person
  | .whole => «rabbi-yochanan-b-napacha»
  | .portion => «rabbi-shimon-b-lakish»

def remainder (v : View) (total reached : Nat) : Nat :=
  if v = .whole ∧ 0 < reached then 0 else total - reached

theorem partial_only (x y : View) (a : sage x = «rabbi-yochanan-b-napacha»)
    (b : sage y = «rabbi-shimon-b-lakish») (n m : Nat) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    (remainder x n m ≠ remainder y n m ↔ 0 < m ∧ m < n) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> simp [sage,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,remainder] at *
  omega

/-- On the qualified reading, earlier awareness of a doubt matters
for the second view only for people subject to a suspended offering. -/
def fixes (v : View) (canBring doubt : Bool) : Prop :=
  v = .portion ∧ canBring ∧ doubt

theorem doubt_can_separate (x y : View) (a : sage x = «rabbi-yochanan-b-napacha»)
    (b : sage y = «rabbi-shimon-b-lakish») (eligible doubt : Bool) :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((¬ (fixes x eligible doubt ↔ fixes y eligible doubt)) ↔ eligible ∧ doubt) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> simp [sage,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»,fixes] at *

theorem priest_not_decisive (x y : View) (a : sage x = «rabbi-yochanan-b-napacha»)
    (b : sage y = «rabbi-shimon-b-lakish») :
    (participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-shmuel-b-yitzhak» = true) ∧
    ((∀ d, fixes x false d ↔ fixes y false d) ∧
    ∃ d, ¬ (fixes x true d ↔ fixes y true d)) := by
  refine ⟨by decide, ?_⟩
  simp only [doubt_can_separate x y a b]
  simp [fixes]

end Talmud.ChangingOffice
