import VerifiedTalmud.Catalog
/-! 2:5:4. Rabbi Yoḥanan compares Rabbi Yose’s wick with Rabbi Shimon’s requirement about the object itself. A universal requirement entails the corresponding condition at the wick. Even when a use for the wick is identified, the requirement as worded alone leaves open both possible findings of liability. -/
namespace Talmud.WickAsAnInstance
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "רִבִּי", "יוֹסֵי", "וְרִבִּי", "שִׁמְעוֹן", "שְׁנֵיהֶן", "אָמְרוּ", "דָבָר", "אֶחָד.", "כְּמַה", "דְרִבִּי", "יוֹסֵי", "אָמַר.", "עַד", "שֶׁיְּהֵא", "לוֹ", "צוֹרֶךְ", "בְּגוּפָהּ", "שֶׁלַּפְּתִילָה.", "כֵּן", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "עַד", "שֶׁיְּהֵא", "לוֹ", "צוֹרֶךְ", "בְּגוּפוֹ", "שֶׁלְּדָבָר.", "מַה", "אִית", "לָךּ", "צוֹרֶךְ", "בְּגוּפָהּ", "שֶׁלַּפְּתִילָה.", "רַבָּנִן", "דְּקַיְסָרִין", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינַא.", "שֶׁכֵּן", "שַׁמָּשֵׁי", "אוּמָּנִין", "מְחָרְכִין", "לֵין.", "כְּמַה", "דְתֵימַר.", "וּשְׂעַר", "רֵישְׁיהוֹן", "לָא", "הִתְחָרַךְ.", "מָהוּ", "מְחָרְכִין", "לֵין.", "מְפַסְפְּסִין", "לֵין."]

def requiresObject (liable needed : Bool) := liable = true → needed = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 22).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase {α : Type} (liable needed : α → Bool) (wick : α) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 6 = ["עַד", "שֶׁיְּהֵא", "לוֹ", "צוֹרֶךְ", "בְּגוּפָהּ", "שֶׁלַּפְּתִילָה."] ∧
     (words.drop 25).take 6 = ["עַד", "שֶׁיְּהֵא", "לוֹ", "צוֹרֶךְ", "בְּגוּפוֹ", "שֶׁלְּדָבָר."]) ∧
    ((∀ x, requiresObject (liable x) (needed x)) → requiresObject (liable wick) (needed wick)) := by
  refine ⟨by decide, ?_⟩
  exact fun h => h wick

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 31).take 6 = ["מַה", "אִית", "לָךּ", "צוֹרֶךְ", "בְּגוּפָהּ", "שֶׁלַּפְּתִילָה."]) ∧
    (requiresObject false true ∧ requiresObject true true) := by
  refine ⟨by decide, ?_⟩
  simp [requiresObject]

end Talmud.WickAsAnInstance
