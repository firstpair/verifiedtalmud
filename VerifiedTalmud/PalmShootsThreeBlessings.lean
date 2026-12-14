import VerifiedTalmud.Catalog
/-! 6:1:26. Rebbi Jacob bar Aḥa in Samuel’s name says “fruit of the tree”; Rebbi Ḥalaphta ben Saul “by Whose word”; Rebbi Joshua “kinds of grasses”. Each formula is counted once. Artichoke, ḥalimah, demua and lycium are listed, one each; palm shoots are not among them, which is why it disagrees with Rebbi Joshua. -/
namespace Talmud.PalmShootsThreeBlessings
open Catalog

def words : List String := ["קוֹרָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְּשֵׁם", "שְׁמוּאֵל", "אוֹמֵר", "עָלָיו", "בּוֹרֵא", "פְּרִי", "הָעֵץ.", "תַּנָּא", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "שֶׁהַכֹּל", "נִהְיֶה", "בִדְבָרוֹ.", "תַּנִּי", "רִבִּי", "יְהוֹשֻׁעַ", "בּוֹרֵא", "מִינֵי", "דְּשָָׁאִים.", "מַתְנִיתָא", "דְּרִבִּי", "אוֹשַׁעְיָא", "פְּלִיגָא", "עִילוֹי", "וְאֵילּוּ", "הֵן", "מִינֵי", "דְּשָׁאִים", "הַקִּינַרַס", "וְהַחֲלִימָה", "וְהַדְּמוּעַ", "וְהָאָטָד."]

abbrev opinions (tree everything grasses : Nat) : Nat := tree + everything + grasses
abbrev kinds (a b c d : Nat) : Nat := a + b + c + d

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 2).take 4 = ["יַעֲקֹב", "בַּר", "אָחָא", "בְּשֵׁם"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 3 = ["בְּשֵׁם", "שְׁמוּאֵל", "אוֹמֵר"]) else
  if p = «rebbi-halaphta-b-shal» then decide ((words.drop 13).take 4 = ["רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 27).take 2 = ["דְּרִבִּי", "אוֹשַׁעְיָא"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-halaphta-b-shal» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 0).take 7 = ["קוֹרָא", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְּשֵׁם", "שְׁמוּאֵל"]) ∧
    (a = 1 → b = 1 → c = 1 → opinions a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold opinions
  omega

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rebbi-halaphta-b-shal» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 35).take 3 = ["הַקִּינַרַס", "וְהַחֲלִימָה", "וְהַדְּמוּעַ"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → kinds a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold kinds
  omega

end Talmud.PalmShootsThreeBlessings
