import VerifiedTalmud.Catalog
/-! 1:1:11. Count openings and beams. One beam is placed at one opening. Apply the same count to the alley with four openings. -/
namespace Talmud.AlleyOpeningsOneBeam
open Catalog

def words : List String := ["תַּנֵּי.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "מָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "שְׁנֵי", "פְתָחִים", "נוֹתֵן", "קוֹרָה", "בְאֶחָד", "מֵהֶן", "וּמַתִּיר.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "לֵוִי.", "אֵין", "הֲלָכָה", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "אָמַר", "רִבִּי", "בָּא.", "וְהוּא", "שֶׁהֶעֱמִיד", "קָנֶה", "וְדוּקְרַן.", "אֲבָל", "אִם", "עָשָׂה", "פַס", "אַרְבָּעָה", "טְפָחִים", "הֲלָכָה", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "וְתַנֵּי", "כֵן.", "מָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "אַרְבָּעָה", "פְתָחִים", "נוֹתֵן", "קוֹרָה", "בְאֶחָד", "מֵהֶן", "וּמַתִּיר.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְהוּא", "שֶׁנָּתַן", "עַל", "הָאֶמְצָעִי.", "אֲבָל", "אִם", "נָתַן", "עַל", "הַחִיצוֹן", "נִיחָא", "עוֹמֵד", "שֶׁכָּאן", "מַתִּיר", "פִּירְצָה", "שֶׁכָּאן.", "וּמִי", "מַתִּיר", "פִּירְצָה", "שֶׁלְּהַלָּן.", "אָמַר", "רִבִּי", "שַׁמַּי.", "תִּיפְתָּר", "כְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "וְלֵית", "אַתְּ", "שְׁמַע", "מִינָּהּ", "כְּלוּם."]

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-levi» then decide ((words.drop 20).take 1 = ["לֵוִי."]) else
  false

theorem textualCase (p b : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 6).take 9 = ["מָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "שְׁנֵי", "פְתָחִים", "נוֹתֵן", "קוֹרָה", "בְאֶחָד", "מֵהֶן"]) ∧
    (p = 2 → b = 1 → p - b = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p b : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 47).take 9 = ["מָבוֹי", "שֶׁיֵּשׁ", "לוֹ", "אַרְבָּעָה", "פְתָחִים", "נוֹתֵן", "קוֹרָה", "בְאֶחָד", "מֵהֶן"]) ∧
    (p = 4 → b = 1 → p - b = 3 ∧ b < p) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AlleyOpeningsOneBeam
