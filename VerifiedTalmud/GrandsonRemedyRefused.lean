import VerifiedTalmud.Catalog
/-! 14:4:7–8. The instruction given to Rabbi Yehoshua ben Levi is tied to avoiding danger. Rabbi Yonatan, who joins Rabbi Ḥanina in it, is not modeled because of namesakes. The first flag marks recovery, the second a charm spoken in that name. He says death would have been better. -/
namespace Talmud.GrandsonRemedyRefused
open Catalog

def paragraph7 : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הֲוָה", "לֵיהּ", "קוֹלוֹס.", "הוֹרוּן", "לֵיהּ", "רִבִּי", "חֲנִינָא", "וְרִבִּי", "יוֹנָתָן", "מִישְׁחוֹק", "תַּחְלוּסִין", "בְּשׁוּבְתָא", "וּמִיתַּן", "גַּו", "חַמְרָא", "עֲתִיקָא", "וְישְׁתֵּי", "וְלָא", "יִסְכָּן."]
def paragraph8 : List String := ["בַּר", "בְּרֵיהּ", "הֲוָה", "לֵיהּ", "בָּלַע.", "אֲתַא", "חַד", "בַּר", "נָשׁ", "וּלְחַשׁ", "לֵיהּ", "מִן", "שְׁמֵיהּ", "דְּיֵשׁוּ", "פַּנְטֵרָא", "וְאִינְשָׁם.", "כְּדִנְפִיק", "אֲמַר", "לֵיהּ.", "מָאן", "לְחַשְׁתְּה", "לֵיהּ.", "אֲמַר", "לֵיהּ.", "מִילַּת", "פַּלָּן.", "אֲמַר", "לֵיהּ.", "נִיחַ", "הֲוָה", "לֵיהּ", "אִילּוּ", "הָוָה", "מַיִית", "וְלָא", "כֵן.", "וַהֲוָות", "לֵיהּ", "כֵּן", "כִּשְׁגָגָה", "שֶׁיּוֹצֵא", "מִלִּפְנֵי", "הַשַּׁלִּיט."]

def words : List String := paragraph7 ++ paragraph8
abbrev permitted (danger : Bool) := danger
abbrev welcome (cured inThatName : Bool) := cured && !inThatName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 1 = ["חֲנִינָא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 3 = ["וְישְׁתֵּי", "וְלָא", "יִסְכָּן."]) ∧
    (permitted d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 51).take 8 = ["נִיחַ", "הֲוָה", "לֵיהּ", "אִילּוּ", "הָוָה", "מַיִית", "וְלָא", "כֵן."]) ∧
    (welcome c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GrandsonRemedyRefused
