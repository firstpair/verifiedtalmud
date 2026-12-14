import VerifiedTalmud.Catalog
/-! 5:5:3–4. A true flag marks an offering with libations, such as the daily offering. The Passover offering has none. They differ in the flag, so the blasts for the Passover offering move to its slaughter. The reason reported in Rabbi Yoḥanan’s name is not modeled. -/
namespace Talmud.BlastsForLibations
open Catalog

def paragraph3 : List String := ["תַּנֵּי.", "תָּמִיד", "שֶׁיֵּשׁ", "לוֹ", "נְסָכִים", "תוֹקְעִין", "לִנְסָכִים.", "פֶּסַח", "שֶׁאֵין", "לוֹ", "נְסָכִים", "[תוֹקְעִין]", "לִשְׁחִיטָתוֹ."]
def paragraph4 : List String := ["דֵּלֹמָה.", "רִבִּי", "זְעוּרָא", "וְרִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "וְרִבִּי", "אַבִּינָּא", "הֲוֹון", "יְתִיבִין.", "אָמַר", "רִבִּי", "אַבִּינָּא.", "מִפְּנֵי", "הָרַמָּאִין.", "אָמַר", "לֵיהּ", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "בְּכָל", "פּוּמָךְ.", "אָמַר", "לֵיהּ", "רִבִּי", "זְעִירָא.", "אֱמוֹר", "לֵיהּ", "בְּפַלְגּוּת", "[פּוּמָך].", "אֲתַא", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִפְּנֵי", "הָרַמָּאִין."]

def words : List String := paragraph3 ++ paragraph4
abbrev blastAtLibation (hasLibation : Bool) := hasLibation

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 15).take 1 = ["זְעוּרָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 17).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 47).take 1 = ["יִרְמְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 50).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 1).take 6 = ["תָּמִיד", "שֶׁיֵּשׁ", "לוֹ", "נְסָכִים", "תוֹקְעִין", "לִנְסָכִים."]) ∧
    (blastAtLibation h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 45).take 6 = ["אֲתַא", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."] ∧
     (words.drop 27).take 2 = ["מִפְּנֵי", "הָרַמָּאִין."]) ∧
    (blastAtLibation a ≠ blastAtLibation b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BlastsForLibations
