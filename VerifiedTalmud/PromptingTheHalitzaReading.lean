import VerifiedTalmud.Catalog
/-! 12:1:7. The chronological reconciliation of the readings affects exactly a panel lacking independent reading competence. Rabbi Yose adds a condition on who prompts the response. Among single prompts it excludes those given by a nonjudge. The report distinguishes actual practice. -/
namespace Talmud.PromptingTheHalitzaReading
open Catalog

def words : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "וְהֵן", "שֶׁיְּהוּ", "הַדַּיָינִים", "יוֹדְעִין", "לַקְרוֹת.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֲפִילוּ", "אֵין", "הַדַּיָינִין", "יוֹדְעִין", "לַקְרוֹת.", "מָאן", "דְּאָמַר.", "וְהֵן", "שֶׁיְּהוּ", "הַדַּיָינִים", "יוֹדְעִין", "לַקְרוֹת.", "עַד", "שֶׁלֹּא", "סָמְכוּהוּ", "לַמִּקְרָא.", "וּמָאן", "דְּאָמַר.", "אֲפִילוּ", "אֵין", "הַדַּיָינִין", "יוֹדְעִין", "לַקְרוֹת.", "מִשֶּׁסָּמְכוּהוּ", "לַמִּקְרָא.", "וְעָנְתָה", "וְאָמְרָה.", "אֵין", "עוֹנָה", "אֶלָּא", "מִפִּי", "אֶחָד.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וּבִלְבַד", "מִפִּי", "הַדַּיָין.", "וְלָא", "עָבְדִין", "כֵּן."]

def panel (later competent : Bool) := later || competent
def prompt (single judge : Bool) := single && judge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 44).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 18).take 9 = ["וְהֵן", "שֶׁיְּהוּ", "הַדַּיָינִים", "יוֹדְעִין", "לַקְרוֹת.", "עַד", "שֶׁלֹּא", "סָמְכוּהוּ", "לַמִּקְרָא."] ∧
     (words.drop 29).take 7 = ["אֲפִילוּ", "אֵין", "הַדַּיָינִין", "יוֹדְעִין", "לַקְרוֹת.", "מִשֶּׁסָּמְכוּהוּ", "לַמִּקְרָא."]) ∧
    (panel true c ≠ panel false c ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s j : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 38).take 5 = ["אֵין", "עוֹנָה", "אֶלָּא", "מִפִּי", "אֶחָד."] ∧
     (words.drop 46).take 6 = ["וּבִלְבַד", "מִפִּי", "הַדַּיָין.", "וְלָא", "עָבְדִין", "כֵּן."]) ∧
    (prompt s j ≠ s ↔ s = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases j <;> decide

end Talmud.PromptingTheHalitzaReading
