import VerifiedTalmud.Catalog
/-! 10:8:1, 10:8:2, 10:8:4. Measure both in whole handbreadths. Assume the other requirements for carrying. Use Aḥa’s report from Rav to confirm the treatment of roots lower than three as ground for this comparison. Follow the negative wording of the aligned text. Count area in beit se’a, height in handbreadths and openings in cubits. Assume the excluded alignment is absent and hold area at its maximum. Use a barrier fit to close the opening. Distinguish hinges and the tied, suspended mat from an unfastened barrier, with either special case sufficient in this model. -/
namespace Talmud.RootsAndHingedBarriers
open Catalog

def paragraph1 : List String := ["משנה:", "אִילָן", "שֶׁהוּא", "מֵיסֵב", "עַל", "הָאָרֶץ", "אִם", "אֵין", "נוֹפוֹ", "גָּבוֹהַּ", "מִן", "הָאָרֶץ", "שְׁלשָׁה", "טְפָחִים", "מְטַלְטְלִין", "תַּחְתָּיו", "שָׁרָשָׁיו", "גְּבוֹהִין", "מִן", "הָאָרֶץ", "שְׁלֹשָׁה", "טְפָחִים", "לֹא", "יֵשֵׁב", "עֲלֵיהֶן.", "הַדֶּלֶת", "שֶׁבַּמּוּקְצֶה", "וְהַחֲדָקִין", "שֶׁבַּפִּירְצָה", "וּמַחֲצֶלֶת", "אֵין", "נוֹעֲלִין", "בָּהֶן", "אֶלָּא", "אִם", "כֵּן", "הָיוּ", "גְּבוֹהִין", "מִן", "הָאָרֶץ:"]
def paragraph2 : List String := ["הלכה:", "וּבִלְבַד", "שֶׁלֹּא", "יְהוּ", "בוֹ", "יוֹתֵר", "מִבֵּית", "סְאָתַיִם.", "וְלֹא", "יְהוּ", "מְחִיצוֹת", "גְּבוֹהוֹת", "עֲשָׂרָה.", "וְלֹא", "יְהוּ", "פִּרְצוֹת", "יוֹתֵר", "מֵעֶשֶׂר.", "וְלֹא", "יְהֵא", "עוֹמֵד", "כְּנֶגֶד", "עוֹמֵד", "וּפָרוּץ", "כְּנֶגֶד", "פָּרוּץ."]
def paragraph4 : List String := ["מַתְנִיתָא", "בְּשֶׁאֵין", "לַהֶן", "צִירִין.", "אֲבָל", "יֵשׁ", "לָהֵן", "צִירִין", "הָדָא", "הִיא", "דְתַנֵּי.", "דֶּלֶת", "גּוֹדֶרֶת", "מַחֲצֶלֶת", "גּוֹדֶרֶת", "קַנְקֶילוֹן", "גּוֹדֶר.", "פּוֹתֵחַ", "וְנוֹעֵל", "בַּשַּׁבָּת", "וְאֵין", "צָרִיךְ", "לוֹמַר", "בְּיוֹם", "טוֹב.", "מַחֲצֶלֶת", "הַקְּשׁוּרָה", "וּתְלוּיָה", "בַשַּׁבָּת", "פּוֹתֵחַ", "וְנוֹעֵל", "בַּשַּׁבָּת", "וְאֵין", "צוֹרֶךְ", "לוֹמַר", "בְּיוֹם", "טוֹב."]
def context10s8p3 : List String := ["פיס׳.", "רִבִּי", "אָחָא", "בְשֵׁם", "רַב.", "אָסוּר", "לִתְלוֹשׁ", "שָׁרְשֵׁי", "זְמוֹרָה", "בַשַּׁבָּת.", "הִיא", "שָׁרְשֵׁי", "אִילָן", "הִיא", "שָׁרְשֵׁי", "כְרוּב.", "בִּגְבוֹהִין", "שְׁלֹשָׁה.", "אֲבָל", "אֵין", "גְּבוֹהִין", "שְׁלֹשָׁה", "כְּאָרֶץ", "הֵם."]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4

def enclosure (area height gap : Nat) (aligned : Bool) :=
  area ≤ 2 ∧ height < 10 ∧ gap ≤ 10 ∧ aligned = false
def close (raised hinges hung : Bool) := raised || hinges || hung

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((context10s8p3.drop 1).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rav» then decide ((context10s8p3.drop 3).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem atThree (b r : Nat) :
    (inPassage «rav-aha» = true ∧
     inPassage «rav» = true ∧
     (context10s8p3.drop 18).take 6 = ["אֲבָל", "אֵין", "גְּבוֹהִין", "שְׁלֹשָׁה", "כְּאָרֶץ", "הֵם."] ∧
     (words.drop 6).take 8 = ["אִם", "אֵין", "נוֹפוֹ", "גָּבוֹהַּ", "מִן", "הָאָרֶץ", "שְׁלשָׁה", "טְפָחִים"] ∧
     (words.drop 16).take 9 = ["שָׁרָשָׁיו", "גְּבוֹהִין", "מִן", "הָאָרֶץ", "שְׁלֹשָׁה", "טְפָחִים", "לֹא", "יֵשֵׁב", "עֲלֵיהֶן."]) ∧
    ((b < 3 ∧ 3 ≤ r) ↔ b ≤ 2 ∧ 2 < r) := by
  refine ⟨by decide, ?_⟩
  omega

theorem twoTens (h g : Nat) :
    ((words.drop 45).take 3 = ["יוֹתֵר", "מִבֵּית", "סְאָתַיִם."] ∧
     (words.drop 48).take 5 = ["וְלֹא", "יְהוּ", "מְחִיצוֹת", "גְּבוֹהוֹת", "עֲשָׂרָה."] ∧
     (words.drop 53).take 5 = ["וְלֹא", "יְהוּ", "פִּרְצוֹת", "יוֹתֵר", "מֵעֶשֶׂר."] ∧
     (words.drop 58).take 8 = ["וְלֹא", "יְהֵא", "עוֹמֵד", "כְּנֶגֶד", "עוֹמֵד", "וּפָרוּץ", "כְּנֶגֶד", "פָּרוּץ."]) ∧
    ((enclosure 2 h 10 false ∧ ¬ enclosure 2 10 g false) ↔ h < 10) := by
  refine ⟨by decide, ?_⟩
  simp [enclosure]

theorem otherFastenings (r f m : Bool) :
    ((words.drop 66).take 4 = ["מַתְנִיתָא", "בְּשֶׁאֵין", "לַהֶן", "צִירִין."] ∧
     (words.drop 83).take 3 = ["פּוֹתֵחַ", "וְנוֹעֵל", "בַּשַּׁבָּת"] ∧
     (words.drop 91).take 4 = ["מַחֲצֶלֶת", "הַקְּשׁוּרָה", "וּתְלוּיָה", "בַשַּׁבָּת"]) ∧
    (close r f m ≠ r ↔ r = false ∧ (f = true ∨ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> cases m <;> decide

end Talmud.RootsAndHingedBarriers
