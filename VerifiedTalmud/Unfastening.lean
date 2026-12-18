import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-! Jerusalem Yevamot 12:1:12–15. MODELING: encode the distinction
between a central act and a sufficient set of actions. These are local
tests with all unmentioned prerequisites fixed. The fabric comparison
concerns a slipper worn alone, not the disputed nested footwear. -/
namespace Talmud.Unfastening
open Catalog

inductive Context where | ritual | possession
open Context

def central (authority : Person) (c : Context) (untie harvest : Prop) :=
  authority = «rav» ∧ match c with
  | ritual => untie
  | possession => harvest

def requirements (authority : Person) (c : Context)
    (untie harvest remove spit cultivate : Prop) :=
  central authority c untie harvest ∧ match c with
  | ritual => remove ∧ spit
  | possession => cultivate

def attribution12 : List String := ["רַב", "אָמַר.", "עִיקַּר", "חֲלִיצָה", "הַתָּרַת", "הָרְצוּעָה.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "בָּא", "בְשֵּׁם", "רַב", "יְהוּדָה", "רִבִּי", "זְרִיקָן", "מָטֵי", "בָהּ", "בְּשֵּׁם", "רַב.", "דִּבְרֵי", "חֲכָמִים.", "חָלְצָה", "וְלֹא", "רָקְקָה.", "רָקְקָה", "וְלֹא", "חָלְצָה.", "לֹא", "עָשָׂה", "כְּלוּם", "עַד", "שֶׁתַּחֲלוֹץ", "וְתָרוֹק.", "אַף", "עַל", "גַּב", "דְּרַב", "אָמַר.", "עַד", "שֶׁתַּחֲלוֹץ", "וְתָרוֹק.", "מוֹדֶה", "רַב.", "עִיקַּר", "חֲלִיצָה", "הַתָּרַת", "הָרְצוּעוֹת."]
def attribution15 : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "יֵשׁ", "מֵהֶן", "שֶׁאָמְרוּ.", "חֲלִיצָתָהּ", "פְּסוּלָה", "וְאִם", "רָצָה", "לְהַחֲזִיר", "יַחֲזִיר.", "וְיֵשׁ", "מֵהֶן", "שֶׁאָמְרוּ.", "חֲלִיצָתָהּ", "כְּשֵׁירָה", "וְאִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "בְּאִמְפִּילִיָיא", "וְהַחוֹלְצָה", "לְקָטָן", "חֲלִיצָתָהּ", "פְּסוּלָה.", "וְאִם", "רָצָה", "לְהַחֲזִיר", "לֹא", "יַחֲזִיר.", "חָלְצָה", "בְּאִמְפִּילִיָיא.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חֲלִיצָתָהּ", "פְּסוּלָה.", "מָאן", "דְּאָמַר.", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "בְּאִמְפִּילִיָיא", "שֶׁלָּעוֹר.", "מָאן", "דְּאָמַר.", "חֲלִיצָתָהּ", "פְּסוּלָה.", "בְּאִמְפִּילִיָיא", "שֶׁלַּבֶּגֶד.", "בְּמַנְעָל", "בְּאִמְפִּילִיָיא.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "חֲלִיצָתָהּ", "פְּסוּלָה.", "מָאן", "דְּאָמַר.", "חֲלִיצָתָהּ", "כְּשֵׁירָה.", "כְּשֶׁהָיְתָה", "בְּאִמְפִּילִיָיא", "שֶׁלַּבֶּגֶד", "וּמַנְעָל", "שֶׁלָּעוֹר.", "מָאן", "דְּאָמַר.", "חֲלִיצָתָהּ", "פְּסוּלָה.", "כְּשֶׁהָיְתָה", "אִנְפִּילִיָיא", "שֶׁלָּעוֹר", "וּמַנְעָל", "שֶׁלָּעוֹר.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "יוֹצְאִין", "בְּאִמְפִּילִיָיא", "בְּיוֹם", "הַכִּיפּוּרִים.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "יוֹצְאִין", "בְּאִמְפִּילִיָיא.", "אָמַר", "רַב", "חִסְדָּא.", "מָאן", "דְּאָמַר.", "יוֹצְאִין.", "בְּאִמְפִּילִיָיא", "שֶׁלַּבֶּגֶד.", "וּמָאן", "דְּאָמַר.", "אֵין", "יוֹצְאִין.", "בְּאִמְפִּילִיָיא", "שֶׁלָּעוֹר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution12.drop 9).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution12.drop 12).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rabbi-zerika» then decide ((attribution12.drop 14).take 2 = ["רִבִּי", "זְרִיקָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution15.drop 1).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem necessary (c : Context) (u h r s w : Prop)
    (ok : requirements «rav» c u h r s w) : (participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-zerika» = true) ∧
    (central «rav» c u h) := by
  refine ⟨by decide, ?_⟩
  exact ok.1

theorem insufficient (c : Context) :
    (participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-zerika» = true) ∧
    (∃ u h r s w, central «rav» c u h ∧ ¬ requirements «rav» c u h r s w) := by
  refine ⟨by decide, ?_⟩
  refine ⟨True,True,True,False,False,?_⟩
  cases c <;> simp [central,requirements]

theorem missing_spit (u h w : Prop) :
    (participant «rabbi-abba» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rabbi-zerika» = true) ∧
    (¬ requirements «rav» ritual u h True False w ∧
    ¬ requirements «rav» ritual u h False True w) := by
  refine ⟨by decide, ?_⟩
  simp [requirements]

theorem harvest (u h r s w : Prop) :
    (central «rav» possession u h ∧ ¬ requirements «rav» possession u h r s w)
      ↔ h ∧ ¬ w := by
  simp [requirements,central]
  <;> grind

-- Timestamps refer to the woman's two acts, if she performs both.
def ordered (authority : Person) (loosen slip : Nat) :=
  authority = «rabbi-yannai» ∧ loosen < slip

def both (authority : Person) (u r : Option Nat) :=
  authority = «rabbi-yannai» ∧ u.isSome ∧ r.isSome

theorem wrong_order (u r : Nat) (different : u ≠ r) :
    (both «rabbi-yannai» (some u) (some r) ∧ ¬ ordered «rabbi-yannai» u r) ↔ r < u := by
  simp [both,ordered]
  omega

theorem delayed (r n : Nat) :
    both «rabbi-yannai» (some (r+n+1)) (some r) ∧
    ¬ ordered «rabbi-yannai» (r+n+1) r := by
  simp [both,ordered]
  <;> omega

theorem lost_order :
    ¬ ∃ f : Bool → Bool → Prop, ∀ u r : Nat, u ≠ r →
      (f (some u).isSome (some r).isSome ↔ ordered «rabbi-yannai» u r) := by
  rintro ⟨f,h⟩
  have early := (h 0 1 (by decide)).mpr ⟨rfl,by decide⟩
  exact (delayed 0 0).2 ((h 1 0 (by decide)).mp early)

inductive Material where | leather | cloth
  deriving DecidableEq
open Material

def slipper (m : Material) := m = leather
def onFast (p : Person) (m : Material) := p = «rav-chisda» ∧ m = cloth

theorem reversal (m : Material) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    (onFast «rav-chisda» m ↔ ¬ slipper m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> simp [onFast,slipper]

theorem different_materials (a b : Material) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((slipper a ∧ onFast «rav-chisda» b) ↔ a ≠ b ∧ slipper a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> simp [onFast,slipper]

end Talmud.Unfastening
