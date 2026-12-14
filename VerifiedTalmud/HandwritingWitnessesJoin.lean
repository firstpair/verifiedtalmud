import VerifiedTalmud.Catalog
/-! 2:4:2–3. A true flag marks the case of this Mishnah, where he concedes that they are believed. A true flag marks Rabbi, a false flag the sages, as in the teaching Rabbi Zeira cites from the school of Rav. -/
namespace Talmud.HandwritingWitnessesJoin
open Catalog

def paragraph2 : List String := ["הלכה:", "זֶה", "אוֹמֵר", "זֶה", "כְתָב", "יָדִי", "כול׳.", "לְמָה", "נִצְרְכָה.", "לְרִבִּי.", "אַף", "עַל", "גַּב", "דְּרִבִּי", "אוֹמֵר.", "צְרִיכִין", "שֶׁיִּצְטָרֵף", "אַחֵר", "עִמָּהֶן.", "מוֹדֶה", "הוּא", "הָכָא", "שֶׁהֵן", "נֶאֱמָנִין."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "זְעִירָא.", "תַּנֵּי", "בִּכְתוֹבּוֹת", "דְּבֵית", "רַב.", "דִּבְרֵי", "רִבִּי", "(לָעְזָר)", "עַל", "הַשְׁטָר", "וְדִבְרֵי", "חֲכָמִים", "בְּמֵעִיד", "עַל", "הַמִּלְוֶה."]

def words : List String := paragraph2 ++ paragraph3
abbrev needsAnother (thisCase : Bool) := !thisCase
abbrev aboutDocument (rabbi : Bool) := rabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 1 = ["לְרִבִּי."]) else
  if p = «rav-zera» then decide ((words.drop 26).take 1 = ["זְעִירָא."]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 15).take 4 = ["צְרִיכִין", "שֶׁיִּצְטָרֵף", "אַחֵר", "עִמָּהֶן."] ∧
     (words.drop 19).take 5 = ["מוֹדֶה", "הוּא", "הָכָא", "שֶׁהֵן", "נֶאֱמָנִין."]) ∧
    (needsAnother t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 34).take 7 = ["עַל", "הַשְׁטָר", "וְדִבְרֵי", "חֲכָמִים", "בְּמֵעִיד", "עַל", "הַמִּלְוֶה."]) ∧
    (aboutDocument r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HandwritingWitnessesJoin
