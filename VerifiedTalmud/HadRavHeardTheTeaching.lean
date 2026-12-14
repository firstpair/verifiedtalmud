import VerifiedTalmud.Catalog
/-! 10:6:2–3. Rabbi Ḥiyya taught the opposite, and Rabbi Yirmeya says Rav would not have ruled so had he heard it. Count the borrower and the guarantor. -/
namespace Talmud.HadRavHeardTheTeaching
open Catalog

def paragraph2 : List String := ["הלכה:", "מִי", "שֶׁפָּרַע", "מִקְצָת", "חוֹבוֹ", "כול׳.", "רַב", "אָמַר.", "עוֹשִׂין", "לוֹ", "קִיּוּם", "בֵּית", "דִּין.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "אֵין", "עוֹשִׂין", "לוֹ", "קִיּוּם", "בֵּית", "דִּין.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "אִילּוּ", "שָׁמַע", "רַב", "מַתְנַיָיה", "לָא", "הֲוָה", "מֵימַר", "הָדָא", "מִילְּתָא."]
def paragraph3 : List String := ["שְׁנַיִם", "שֶׁהָיוּ", "בְעִיר", "אַחַת", "כול׳.", "וְאֵין", "יְכוֹלִין", "לְהוֹצִיא", "שְׁטָר", "חוֹב", "זֶה", "עַל", "זֶה", "כול'.", "כְּגוֹן", "דָּמְרִין", "כֵּן.", "אֲנִי", "פְלוֹנִי", "בֵּן", "פְּלוֹנִי", "לוֹוֶה", "מִמְּךָ", "פְלוֹנִי", "וּפְלוֹנִי", "עָרֵב."]

def words : List String := paragraph2 ++ paragraph3
abbrev ravWouldSay (heardTeaching : Bool) := !heardTeaching

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 2 = ["רַב", "אָמַר."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 14).take 2 = ["רִבִּי", "חִיָיה."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 23).take 2 = ["רִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 25).take 9 = ["אִילּוּ", "שָׁמַע", "רַב", "מַתְנַיָיה", "לָא", "הֲוָה", "מֵימַר", "הָדָא", "מִילְּתָא."]) ∧
    (ravWouldSay h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b g : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 55).take 5 = ["לוֹוֶה", "מִמְּךָ", "פְלוֹנִי", "וּפְלוֹנִי", "עָרֵב."]) ∧
    (b = 1 → g = 1 → b + g = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HadRavHeardTheTeaching
