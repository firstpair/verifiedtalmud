import VerifiedTalmud.Catalog
/-! 5:3:1, 5:3:2. Measure from an arbitrary floor level in fingerbreadths. Compare the exact three words of explanation in Yoḥanan’s and Ḥiyya’s teachings before the citation of the psalm of Asaph. The equality checks wording and leaves the cosmological claim open. Use the two directions of the high priest’s movement. Compare reversing direction while the Ark stays in place with changing the presence of the Ark. -/
namespace Talmud.TheFoundationStoneAndTheLight
open Catalog

def paragraph1 : List String := ["משנה:", "מִשֶּׁנִּיטַּל", "הָאָרוֹן", "אֶבֶן", "הָיְתָה", "שָׁם", "מִימוֹת", "הַנְּבִיאִים", "הָרִאשׁוֹנִים", "וּשְׁתִיָיה", "הָיְתָה", "נִקְרֵאת", "גְּבוֹהָ", "מִן", "הָאָרֶץ", "שָׁלשָׁה", "אֶצְבָּעוֹת", "וְעָלֶיהָ", "הָיָה", "נוֹתֵן:"]
def paragraph2 : List String := ["הלכה:", "תַּנֵּי.", "עַד", "שֶׁלֹּא", "נִיטַּל", "הָאָרוֹן", "הָיָה", "נִכְנַס", "וְיוֹצֵא", "לְאוֹרוֹ", "שֶׁלְאָרוֹן.", "מִשֶּׁנִּיטָל", "הָאָרוֹן", "הָיָה", "מְגַשֵּׁשׁ", "וְנִכְנָס", "מְגַשֵּׁשׁ", "וְיוֹצֵא."]
def context5s3p3 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "לָמָּה", "נִקְרָא", "שְׁמָהּ", "אֶבֶן", "שְׁתִיָיה.", "שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "וְלָמָּה", "נִקְרָא", "אֶבֶן", "שְׁתִיָיה.", "שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם.", "כָּתוּב", "מִזְמוֹר", "לְאָסָף", "אֵל", "אֱלֹהִים", "י״י", "דִּבֶּר", "וַיִּקְרָא", "אָרֶץ", "וגו׳.", "מִצִּיּוֹן", "מִכְלַל", "יוֹפִי", "אֱלֹהִים", "הוֹפִיעַ.", "וְאוֹמֵר", "הִנְנִי", "יִסַּד", "בְּצִיּוֹן", "אָבֶן", "וגו׳."]
def words : List String := paragraph1 ++ paragraph2

def aboveFloor (floor : Nat) := floor + 3
def explanation (start : Nat) := (context5s3p3.drop start).take 3
inductive Guide where
  | light | touch
  deriving DecidableEq
def journey (arkPresent : Bool) : Guide × Guide :=
  if arkPresent then (.light,.light) else (.touch,.touch)
def guide (arkPresent entering : Bool) :=
  if entering then (journey arkPresent).1 else (journey arkPresent).2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context5s3p3.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-chiyya» then decide ((context5s3p3.drop 11).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיה."]) else
  if p = «asaph-son-of-berachiah» then decide ((context5s3p3.drop 22).take 2 = ["מִזְמוֹר", "לְאָסָף"]) else
  false

theorem sameExplanation (f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «asaph-son-of-berachiah» = true ∧
     (context5s3p3.drop 8).take 3 = ["שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם."] ∧
     (context5s3p3.drop 18).take 3 = ["שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם."] ∧
     (words.drop 3).take 17 = ["אֶבֶן", "הָיְתָה", "שָׁם", "מִימוֹת", "הַנְּבִיאִים", "הָרִאשׁוֹנִים", "וּשְׁתִיָיה", "הָיְתָה", "נִקְרֵאת", "גְּבוֹהָ", "מִן", "הָאָרֶץ", "שָׁלשָׁה", "אֶצְבָּעוֹת", "וְעָלֶיהָ", "הָיָה", "נוֹתֵן:"]) ∧
    (aboveFloor f - f = 3 ∧ explanation 8 = explanation 18 ∧ (explanation 8).length = 3) := by
  refine ⟨by decide, ?_⟩
  refine ⟨?_, by decide⟩
  unfold aboveFloor
  omega

theorem inBothDirections (a e : Bool) :
    ((words.drop 22).take 9 = ["עַד", "שֶׁלֹּא", "נִיטַּל", "הָאָרוֹן", "הָיָה", "נִכְנַס", "וְיוֹצֵא", "לְאוֹרוֹ", "שֶׁלְאָרוֹן."] ∧
     (words.drop 31).take 7 = ["מִשֶּׁנִּיטָל", "הָאָרוֹן", "הָיָה", "מְגַשֵּׁשׁ", "וְנִכְנָס", "מְגַשֵּׁשׁ", "וְיוֹצֵא."]) ∧
    (guide a e = guide a (!e) ∧ guide a e ≠ guide (!a) e ∧ (guide a e = .touch ↔ a = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.TheFoundationStoneAndTheLight
