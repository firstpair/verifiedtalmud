import VerifiedTalmud.Catalog
/-! 6:3:4. Under the attribution of the Mishnah and the school of Rabbi Yannai’s diagnostic, Rabbi Meir and Rabbi Yose differ exactly for a tie that requires cutting. Only Rabbi Meir’s classification among these two can distinguish a pair of skins on the evidence of their ties, and it does so exactly when the need to cut differs. -/
namespace Talmud.PermanentTiesOnSkins
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "כָּל", "חֲמָתוֹת", "צְרוּרוֹת", "טְהוֹרוֹת", "חוּץ", "מִשֶּׁל", "עֲרָבִיִים.", "רִבִּי", "מֵאִיר", "אוֹמֵר", "צְרוּר", "הַשָּׁעָה", "טְהוֹרוֹת", "צְרוּר", "עוֹלָם", "טְמֵאוֹת.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "כָּל", "חֲמָתוֹת", "צְרוּרוֹת", "טְהוֹרוֹת.", "אִית", "תַּנָּיֵי", "תַּנֵּי", "מָחְלַף.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יָסָא", "כְּמַתְנִיתִין.", "אָמַר", "רִבִּי", "יוּדָן", "סֵימָנָא", "דְּכֵלִים", "כִּלְאַיִם", "דִּלֹ", "כֵן", "מַה", "בֵּין", "צְרוּר", "עוֹלָם", "מַה", "בֵּין", "צְרוּר", "שָׁעָה.", "דְּבֵי", "רִבִּי", "יַנַּאי", "אָמְרֵי", "צְרוּר", "עוֹלָם", "צָרִיךְ", "חִיתּוּךְ", "צְרוּר", "שָׁעָה", "אֵינוֹ", "צָרִיךְ", "חִיתּוּךְ."]

def susceptible (p : Person) (cutNeeded : Bool) := decide (p = «rabbi-meir») && cutNeeded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 9).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 54).take 2 = ["רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 9).take 9 = ["רִבִּי", "מֵאִיר", "אוֹמֵר", "צְרוּר", "הַשָּׁעָה", "טְהוֹרוֹת", "צְרוּר", "עוֹלָם", "טְמֵאוֹת."] ∧
     (words.drop 18).take 7 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "כָּל", "חֲמָתוֹת", "צְרוּרוֹת", "טְהוֹרוֹת."]) ∧
    (susceptible «rabbi-meir» c ≠ susceptible «rabbi-yose-b-chalafta» c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 57).take 9 = ["צְרוּר", "עוֹלָם", "צָרִיךְ", "חִיתּוּךְ", "צְרוּר", "שָׁעָה", "אֵינוֹ", "צָרִיךְ", "חִיתּוּךְ."]) ∧
    ((susceptible «rabbi-meir» a ≠ susceptible «rabbi-meir» b ↔ a ≠ b) ∧ susceptible «rabbi-yose-b-chalafta» a = susceptible «rabbi-yose-b-chalafta» b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.PermanentTiesOnSkins
