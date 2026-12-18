import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReservedTithes
open Catalog
set_option autoImplicit false

/-! Jerusalem Talmud Demai 6:2:9–13. Restrict the holding history
to the expressly discussed sale, resale to a third party and return.
Keep the separate fixed-term and perpetual clauses apart. -/
inductive Claim where | continuous | current
  deriving DecidableEq

def source : Claim → Person
  | .continuous => «rabbi-chiyya»
  | .current => «rabbi-oshaya»

structure History where
  sold : Bool
  back : Bool
  valid : back = true → sold = true

def reserved (v : Claim) (h : History) : Prop :=
  h.sold = false ∨ (h.back ∧ v = .current)

def attribution11 : List String := ["שֶׁיְּהוּ", "כָּל", "הַמַּעְשְׂרוֹת", "שֶׁלִּי", "כָּל", "זְמָן", "שֶׁהוּא", "לְפָנָיו", "יְהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלּוֹ", "כָּל", "זְמָן", "שֶׁהוּא", "לְפָנָיו.", "מְכָרָהּ", "לְאַחֵר", "אֵין", "לוֹ", "בְּמַעְשְׂרוֹת.", "חָזַר", "וּלְקָחָהּ", "מִמֶּנּוּ.", "תַּנִּי", "רִבִּי", "חִיָיא", "אֵין", "לוֹ", "בְמַעְשְׂרוֹת.", "תַּנִּי", "רִבִּי", "הוֹשַׁעְיָא", "יֵשׁ", "לוֹ", "בְמַעְשְׂרוֹת.", "אַתְיַָין", "אִילֵּין", "פְּלוּגְוָותָא", "כְאִילֵּין", "פְּלוּגְוָותָא.", "דְּתַנֵּינָן", "תַּמָּן", "שֶׁהַמְגָרֵשׁ", "אֶת", "הָאִשָּׁה", "וְהֶחֱזִירָהּ", "עַל", "שֵׁם", "כְּתוּבָתָהּ", "הָרִאשׁוֹנָה", "הֶחֱזִירָהּ.", "תַּנָּא", "רִבִּי", "חָנִין", "קוֹמֵי", "רִבִּי", "לָא", "תְּרֵין", "אֲמוֹרָאִין", "חַד", "אָמַר", "לִכְתוּבָה", "אֲבָל", "לֹא", "לִתְנָאִין", "וְחָרָנָה", "אָמַר", "בֵּין", "לִכְתוּבָה", "בֵּין", "לִתְנָאִין.", "מָאן", "דְּאָמַר", "לִכְתוּבָה", "אֲבָל", "לֹא", "לִתְנָאִין", "יֵשׁ", "לוֹ", "בְמַעְשְׂרוֹת.", "וּמָאן", "דְּאָמַר", "בֵּין", "לִכְתוּבָה", "בֵּין", "לִתְנָאִין", "אֵין", "לֹו", "בְמַעְשְׂרוֹת.", "וְהָתַנִּי", "קִיבֵּל", "שָׂדֶה", "מִכּוֹהֶנֶת", "הַמַּעְשְׂרוֹת", "שֶׁלָּהּ.", "נִישְׂאֵת", "לְיִשְׂרָאֵל", "חוֹלְקִין", "בְּמַעְשְׂרוֹת.", "נִתְאַרְמְלָה", "אוֹ", "נִתְגָּרְשָׁה", "חָזְרָה", "לִתְחִילָּתָהּ.", "כָּאן", "שֶׁמָּכַר", "כָּאן", "שֶׁקִּיבֵּל.", "וְהָתַנִּי", "רִבִּי", "חִיָיא", "מָכְרָה.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדַּוּמָא", "תַּמָּן", "יָצָאת", "מֵרְשׁוּת", "שְׁנֵֵיהֶן.", "בְּרַם", "הָכָא", "יָצָאת", "מֵרְשׁוּת", "מוֹכֵר", "וְלֹא", "יָצָאת", "מֵרְשׁוּת", "לוֹקֵחַ."]
def attribution12 : List String := ["כֹּהֵן", "שֶׁמָּכַר", "שָׂדֶה", "לְיִשְׂרָאֵל", "וְאָמַר", "לוֹ", "עַל", "מְנָת", "שֶׁיְּהוּ", "הַמַּעְשְׂרוֹת", "שֶׁלּוֹ", "אַרְבַּע", "אוֹ", "חָמֵשׁ", "שָׁנִים", "יָכוֹל", "הוּא", "לִמְחוֹת", "בְּיָדוֹ", "שֶׁלֹּא", "לִיטְעָהּ", "כֶּרֶם", "שֶׁלֹּא", "לְזוֹרְעָהּ", "אִ[י]סָּטִיס", "שֶׁלֹּא", "לַעֲשׂוֹתָהּ", "שְׂדֵה", "קָנִים.", "שֶׁלִּי", "לְעוֹלָם", "אֵינוֹ", "יָכוֹל", "לִמְחוֹת", "בְּיָדוֹ", "שֶׁלֹּא", "לִיטְעָהּ", "כֶּרֶם", "שֶׁלֹּא", "לְזוֹרְעָהּ", "אִיסָּטִיס", "שֶׁלֹּא", "לַעֲשׂוֹתָהּ", "שְׂדֵה", "קָנִים.", "אֲתָא", "עוּבְדָא", "קוֹמֵי", "רִבִּי", "אָחָא", "בַּר", "עוּלָּא", "וְחִיְיבָהּ", "מִיתַּן", "לֵיהּ", "חַד", "מִן", "עֲשַׂרְתֵּי", "דְקָנְיָא."]

def participant (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((attribution11.drop 52).take 2 = ["רִבִּי", "חָנִין"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution11.drop 55).take 2 = ["רִבִּי", "לָא"]) else
  if p = «rebbi-samuel-b-eudaimon» then decide ((attribution11.drop 113).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדַּוּמָא"]) else
  if p = «rabbi-acha-b-ulla» then decide ((attribution12.drop 48).take 4 = ["רִבִּי", "אָחָא", "בַּר", "עוּלָּא"]) else
  false

theorem only_return (v w : Claim) (a : source v = «rabbi-chiyya») (b : source w = «rabbi-oshaya»)
    (h : History) :
    (participant «rebbi-hanin» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    ((¬ (reserved v h ↔ reserved w h)) ↔ h.back = true) := by
  refine ⟨by decide, ?_⟩
  have k := h.valid
  cases v <;> cases w <;> simp [source,«rabbi-chiyya»,«rabbi-oshaya»,reserved] at *
  grind

def possesses (h : History) := h.sold = false ∨ h.back

theorem ownership_insufficient (v : Claim) (a : source v = «rabbi-chiyya») :
    (participant «rebbi-hanin» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    (¬ ∃ f : Prop → Prop, ∀ h, f (possesses h) ↔ reserved v h) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [source,«rabbi-chiyya»,«rabbi-oshaya»] at a
  rintro ⟨f,correct⟩
  have before := correct ⟨false,false,by simp⟩
  have after := correct ⟨true,true,by simp⟩
  simp [possesses,reserved] at before after
  contradiction

theorem ownership_suffices (v : Claim) (a : source v = «rabbi-oshaya») (h : History) :
    (participant «rebbi-hanin» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    (reserved v h ↔ possesses h) := by
  refine ⟨by decide, ?_⟩
  cases v <;> simp [source,«rabbi-chiyya»,«rabbi-oshaya»,reserved,possesses] at *

/-- Fixed terms at 6:2:12 are exactly four and five years.
The objection concerns a change to one of the three listed uses. -/
inductive Term where | four | five | perpetual
  deriving DecidableEq

def active (term : Term) (elapsed : Nat) : Prop :=
  match term with
  | .four => elapsed < 4
  | .five => elapsed < 5
  | .perpetual => True

def veto (t : Term) (elapsed : Nat) := active t elapsed ∧ t ≠ .perpetual

theorem veto_not_entitlement (t : Term) (year : Nat) :
    (participant «rabbi-acha-b-ulla» = true) ∧
    ((active t year ∧ ¬ veto t year) ↔ t = .perpetual) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [active,veto]

theorem term_evidence (t : Term) :
    (participant «rabbi-acha-b-ulla» = true) ∧
    ((veto t 0 ∧ ¬ veto t 4) ↔ t = .four) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [active,veto]

/-- Rabbi Aḥa bar Ulla's award of a tenth in reeds.
Assume whole units and an exact division. No term length is
specified for the actual decision. -/
def award (reeds paid : Nat) := 10 * paid = reeds

theorem two_lots (a b : Nat) :
    (participant «rabbi-acha-b-ulla» = true) ∧
    (((∃ paid, award (a+b) paid) ∧ ¬ ∃ x y, award a x ∧ award b y) ↔
    a % 10 + b % 10 = 10) := by
  refine ⟨by decide, ?_⟩
  unfold award
  constructor
  · rintro ⟨⟨p,h⟩,no⟩
    apply Classical.byContradiction
    intro falseCase
    exact no ⟨a/10,b/10,by omega,by omega⟩
  · intro h
    refine ⟨⟨(a+b)/10,by omega⟩,?_⟩
    rintro ⟨x,y,_,_⟩
    omega

theorem actual_share_without_veto (reeds : Nat) :
    (participant «rabbi-acha-b-ulla» = true) ∧
    ((∃ term elapsed paid, active term elapsed ∧ ¬ veto term elapsed ∧
      award reeds paid ∧ 0 < paid) ↔
      0 < reeds ∧ reeds % 10 = 0) := by
  refine ⟨by decide, ?_⟩
  unfold award
  constructor
  · rintro ⟨_,_,p,_,_,_,_⟩
    omega
  · intro h
    exact ⟨.perpetual,0,reeds/10,trivial,by simp [veto],by omega,by omega⟩

end Talmud.ReservedTithes
