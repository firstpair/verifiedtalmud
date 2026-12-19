import VerifiedTalmud.Catalog
/-! 2:5:3. For the comparison with olive residue take elapsed months as completed months. Count from zero so the first twelve monthly intervals are new. Rav Sheshet reports Rav’s distinction between wet and dry grape remnants. The olive-residue comparison uses time. After a full twelve months every further elapsed month is on the old side. -/
namespace Talmud.DatingOliveResidue
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "וְכֵן", "בְּגֶפֶת", "חֲדָשָׁה.", "אֲבָל", "בִּישָׁנָה", "טָהוֹר.", "אֵי", "זוֹ", "הִיא", "חֲדָשָׁה.", "בְּתוֹךְ", "י״ב", "חוֹדֶשׁ.", "יְשָׁנָה", "לְאַחַר", "י״ב", "חוֹדֶשׁ."]

def context2s5p2 : List String := ["הלכה:", "הַחַרְצַנִּים", "וְהַזָּגִין", "שֶׁלְּגוֹיִם", "כול׳.", "רַב", "שֵׁשֶׁת", "בְּשֵׁם", "רַב.", "לַחִים", "אֲסוּרִין", "אֲפִילוּ", "בִּהֲנָאָה.", "יְבֵישִׁין", "מוּתָּרִין", "אֲפִילוּ", "בַּאֲכִילָה.", "וְהָא", "תַנִּינָן.", "אֵינוֹ", "נַעֲשֶׂה", "יֵין", "נֶסֶךְ", "עַד", "שֶׁיֵּרֵד", "לַבּוֹר.", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "יוּדָה.", "בְּמֵשִׁלָם", "לְתוֹךְ", "הַבּוֹר", "הִיא", "מַתְנִיתָא."]
def withinYear (elapsed : Nat) := decide (elapsed < 12)
def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((context2s5p2.drop 5).take 3 = ["רַב", "שֵׁשֶׁת", "בְּשֵׁם"]) else
  if p = «rav» then decide ((context2s5p2.drop 8).take 3 = ["רַב.", "לַחִים", "אֲסוּרִין"]) else
  false

theorem textualCase (n : Nat) :
    ((words.drop 8).take 7 = ["אֵי", "זוֹ", "הִיא", "חֲדָשָׁה.", "בְּתוֹךְ", "י״ב", "חוֹדֶשׁ."]) ∧
    (withinYear n = true ↔ n ∈ List.range 12) := by
  refine ⟨by decide, ?_⟩
  simp [withinYear]

theorem consequence (n : Nat) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 4 = ["יְשָׁנָה", "לְאַחַר", "י״ב", "חוֹדֶשׁ."]) ∧
    (withinYear (12+n) = false) := by
  refine ⟨by decide, ?_⟩
  simp [withinYear]

end Talmud.DatingOliveResidue
