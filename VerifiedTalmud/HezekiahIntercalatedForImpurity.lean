import VerifiedTalmud.Catalog
/-! 1:2:25–26. The first flag says the reason is impurity, the second that the ruling follows Rebbi Yose of the baraita (the Tanna rabbi-yose-b-chalafta), who cites Hezekiah. Other Tannaim forbid it. Intercalation for impurity requires the view that permits it; the opposing Tannaim read “not as written” as a criticism of Hezekiah. -/
namespace Talmud.HezekiahIntercalatedForImpurity
open Catalog

def paragraph25 : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "מְעַבְּרִין", "מִפְּנֵי", "הַטּוּמְאָה.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "מְעַבְּרִין.", "שֶׁכֵּן", "מָצִינוּ", "בְחִזְקִיָּה", "שֶׁעִיבֵּר", "מִפְּנֵי", "הַטּוּמְאָה.", "שֶׁנֶּאֱמַר", "כִּי", "מַרְבִּית", "הָעָם", "מֵאֶפְרַיִם", "וּמְנַשֶּׁה", "וְיִשָּׂשׂכָר", "וּזְבוּלוּן", "לֹא", "הִטֶּהָרוּ", "כִּי", "אָכְלוּ", "אֶת", "הַפֶּסַח", "בְּלֹא", "כַכָּתוּב", "כִּי", "הִתְפַּלֵּל", "יְחִזְקִיָּהוּ", "לֵאמֹר", "יְהֹוָה", "הַטּוֹב", "יְכַפֵּר", "בְּעַד.", "רִבִּי", "שִׁמְעוֹן", "אוֹמֵר.", "אַף", "עַל", "פִּי", "שֶׁעִיבְּרוּ", "נִיסָן", "אֵין", "מְעוּבָּר", "אֶלָּא", "אֲדָר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "שִׁמְעוֹן.", "עִישֶּׂה", "יְחִזְקִיָּהוּ", "לְצִיבּוּר", "לַעֲשׂוֹת", "פֶּסַח", "שֵׁינִי."]
def paragraph26 : List String := ["אִית", "תַּנָּיֵי", "תַנֵּי.", "מְעַבְּרִין", "מִפְּנֵי", "הַטּוּמְאָה.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֵין", "מְעַבְּרִין.", "מָאן", "דְּאָמַר", "אֵין", "מְעַבְּרִין.", "מִינָהּ", "כִּי", "אָכְלוּ", "אֶת", "הַפֶּסַח", "בְּלֹא", "כַכָּתוּב.", "וּמָאן", "דָּמַר", "מְעַבְּרִין.", "מַה", "מְקַיֵים", "בְּלֹא", "כַכָּתוּב.", "מִפְּנֵי", "שֶׁעִיבְּרוּ", "נִיסָן", "וְאֵין", "מְעַבְּרִין", "אֶלָּא", "אֲדָר.", "וַתְיָיא", "כַּיי", "דָּמַר", "רִבִּי", "סִימוֹן", "בַּר", "זְבִיד.", "גּוּלְגּוֹלֶת", "אָרְנָן", "הַיְּבוּסִי", "מָצְאוּ", "תַּחַת", "הַמִּזְבֵּחַ."]

def words : List String := paragraph25 ++ paragraph26
abbrev intercalate (impurity yoseView : Bool) : Bool := impurity && yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «hezekiah» then decide ((words.drop 13).take 1 = ["בְחִזְקִיָּה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 7).take 4 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "מְעַבְּרִין."]) ∧
    (intercalate true true = true ∧ intercalate true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «hezekiah» = true ∧
     (words.drop 4).take 3 = ["מְעַבְּרִין", "מִפְּנֵי", "הַטּוּמְאָה."]) ∧
    (intercalate a b = false ↔ (a = false ∨ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HezekiahIntercalatedForImpurity
