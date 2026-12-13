import VerifiedTalmud.Catalog
/-! 3:10:2. With worship of the image given, Rabbi Shimon’s default and the Sages’ default give different decisions precisely when worship of the tree is unknown. If both defaults yield the same answer, the evidence specifies that very answer. This models Rav Ḥisda’s two explicit cases of agreement. -/
namespace Talmud.HisdaOnAnUnspecifiedTree
open Catalog

def words : List String := ["הלכה:", "אֵיזוֹ", "הִיא", "אֲשֵׁירָה", "כול׳.", "אָמַר", "רַב", "חִסְדָּא.", "בִּסְתָם", "חֲלוּקִין.", "מָה", "נָן", "קַיָימִין.", "אִם", "דָּבָר", "בָּרִיא", "שֶׁהֵן", "עוֹבְדִין", "לַצּוּרָה", "וְלָאִילָן", "דִּבְרֵי", "הַכֹּל", "אָסוּר.", "וְאִם", "דָּבָר", "בָּרִיא", "שֶׁהֵן", "עוֹבְדִין", "לַצּוּרָה", "וְאֵינָן", "עוֹבְדִין", "לָאִילָן", "דִּבְרֵי", "הַכֹּל", "מוּתָּר.", "אֶלָּא", "כֵן", "אֲנָן", "קַיָימִין", "בִּסְתָם.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "סְתָמָן", "עוֹבְדִין", "לַצּוּרָה", "וְלָאִילָן.", "וְרַבָּנִן", "אָמְרֵי.", "סְתָמָן", "עוֹבְדִין", "לַצּוּרָה", "וְאֵינָן", "עוֹבְדִין", "לָאִילָן.", "וְקַשְׁיָא.", "רִבִּי", "שִׁמְעוֹן", "חָלוּק", "עַל", "הַחֲכָמִים", "וְעוֹשֶׂה", "מַעֲשֶׂה", "כַּיּוֹצֵא", "בּוֹ."]

def forbidden (evidence : Option Bool) (assumeTree : Bool) := evidence.getD assumeTree

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 6).take 2 = ["רַב", "חִסְדָּא."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 40).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (e : Option Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 2 = ["בִּסְתָם", "חֲלוּקִין."] ∧
     (words.drop 43).take 4 = ["סְתָמָן", "עוֹבְדִין", "לַצּוּרָה", "וְלָאִילָן."] ∧
     (words.drop 49).take 6 = ["סְתָמָן", "עוֹבְדִין", "לַצּוּרָה", "וְאֵינָן", "עוֹבְדִין", "לָאִילָן."]) ∧
    (forbidden e true ≠ forbidden e false ↔ e = none) := by
  refine ⟨by decide, ?_⟩
  cases e <;> simp [forbidden]

theorem consequence (e : Option Bool) (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 3 = ["דִּבְרֵי", "הַכֹּל", "אָסוּר."] ∧
     (words.drop 32).take 3 = ["דִּבְרֵי", "הַכֹּל", "מוּתָּר."]) ∧
    ((forbidden e true = b ∧ forbidden e false = b) ↔ e = some b) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> simp [forbidden]

end Talmud.HisdaOnAnUnspecifiedTree
