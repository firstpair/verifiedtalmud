import VerifiedTalmud.Catalog
/-! 3:1:5. The two-field case in Rabbi Yoḥanan’s name and Rav Ḥisda’s north and south case share the same obstacle. Omitting the intervening strip defeats the proposed continuity test even with both ends intended. Adding intent for the middle changes whether the modeled continuity condition holds exactly when both endpoints are selected. The condition alone does not establish acquisition. -/
namespace Talmud.RavHisdaInterruptedFields
open Catalog

def words : List String := ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "שְׁתֵּי", "שָׂדוֹת", "בְּנִיכְסֵי", "הַגֵּר", "הַמֵּיצַר", "בֵּנְתַיִים.", "תָּלַשׁ", "מֵאַחַת", "מֵהֶן", "לִקְנוֹת", "חֲבֵירָתָהּ", "וְלֹא", "לִקְנוֹת", "הַמֵּיצַר.", "הִיא", "נִקְנֵית", "וַחֲבֵירָתָהּ", "אֵינָהּ", "נִקְנֵית.", "רִבִּי", "זֵירָא", "בְעָא", "קוֹמֵי", "רִבִּי", "יָסָא.", "נִתְכַּוֵון", "לִקְנוֹת", "[מִן]", "הַמֵּיצַר.", "וּשְׁרַע", "מִינָּהּ.", "אָמַר", "רַב", "חִסְדָּא.", "בְּנִיכְסֵי", "הַגֵּר", "תָּלַשׁ", "צְפוֹנָהּ", "שֶׁלַּשָּׂדֶה", "לִקְנוֹת", "דְּרוֹמָהּ", "וְלֹא", "אֶמְצַעִיתָהּ.", "צְּפוֹנָהּ", "נִקְנֵית", "דְּרוֹמָהּ", "לֹא", "נִקְנֵית", "תַּמָּן", "תַּנִּינָן.", "אִם", "הָיָה", "מְחוּבָּר", "לַקַּרְקַע", "וְתָלַשׁ", "כָּל", "שֶׁהוּא", "קָנָה.", "שְׁמוּאֵל", "אָמַר.", "לֹא", "קָנָה", "אֶלָּא", "מַה", "שֶׁתָּלַשׁ.", "אָמַר", "רִבִּי", "אֶבְדַּומָא", "נְחוּתָה", "בְּנִיכְסֵי", "הַגֵּר", "אִתְאֲמַר.", "רַב", "חִסְדָּא", "אָמַר", "רִבִּי", "יִצְחָק.", "בְּגִין", "דְּלָא", "תֵימַר", "קַשְׁיָא", "לִשְׁמוּאֵל", "אַתֲּ", "מַר", "בְּנִיכְסֵי", "הַגֵּר", "אִיתְאֲמָרַת."]

def farSide (near middle far : Bool) := near && middle && far

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-chisda» then decide ((words.drop 37).take 2 = ["רַב", "חִסְדָּא."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 13 = ["תָּלַשׁ", "מֵאַחַת", "מֵהֶן", "לִקְנוֹת", "חֲבֵירָתָהּ", "וְלֹא", "לִקְנוֹת", "הַמֵּיצַר.", "הִיא", "נִקְנֵית", "וַחֲבֵירָתָהּ", "אֵינָהּ", "נִקְנֵית."] ∧
     (words.drop 44).take 9 = ["לִקְנוֹת", "דְּרוֹמָהּ", "וְלֹא", "אֶמְצַעִיתָהּ.", "צְּפוֹנָהּ", "נִקְנֵית", "דְּרוֹמָהּ", "לֹא", "נִקְנֵית"]) ∧
    (farSide a false b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 6 = ["שְׁתֵּי", "שָׂדוֹת", "בְּנִיכְסֵי", "הַגֵּר", "הַמֵּיצַר", "בֵּנְתַיִים."] ∧
     (words.drop 48).take 5 = ["צְּפוֹנָהּ", "נִקְנֵית", "דְּרוֹמָהּ", "לֹא", "נִקְנֵית"]) ∧
    (farSide a false b ≠ farSide a true b ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RavHisdaInterruptedFields
