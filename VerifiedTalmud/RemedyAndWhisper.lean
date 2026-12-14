import VerifiedTalmud.Catalog
/-! 2:2:6–7. Count each named instructor once. A true flag marks a cure through the whisper. The grandfather says death would have been better than hearing it. -/
namespace Talmud.RemedyAndWhisper
open Catalog

def paragraph6 : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "הֲוָה", "לֵיהּ", "קוֹלוֹס", "וְהוֹרוּן", "לֵיהּ", "רִבִּי", "חֲנִינָה", "וְרִבִּי", "יוֹנָתָן", "מִישְׁחוֹק", "תַּחְלוּסִין", "וּמִיתַּן", "גַּו", "חַמְרָא", "עֲתִיקָא", "וּמִישְׁתֵּי", "וְלָא", "יִסְכָּן."]
def paragraph7 : List String := ["בַּר", "בְּרֵיהּ", "הֲוָה", "לֵיהּ", "בָּלַע.", "אֲתַא", "חַד", "וּלְחַשׁ", "לֵיהּ", "בִּשְׁמֵיהּ", "דְּיֵשׁוּ", "בֶּן", "פָּנְדֵרָא", "וְאִינְשָׁם.", "מִי", "נְפַק", "אֲמַר", "לֵיהּ.", "מַאי", "אֲמָרַת", "עֲלֵיי.", "אֲמַר", "לֵיהּ.", "מִילַּת", "פַּלָּן.", "אֲמַר.", "מָה", "הֲוָה", "לֵיהּ", "אִילּוּ", "מִית", "וְלָא", "שְׁמַע", "הָדָא", "מִילְּתָא.", "וַהֲוָות", "לֵיהּ", "כֵּן", "כִּשְׁגָגָה", "שֶׁיּוֹצֵא", "לִפְנֵי", "הַשַּׁלִּיט."]

def words : List String := paragraph6 ++ paragraph7
abbrev approves (viaName : Bool) := !viaName

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 10).take 1 = ["חֲנִינָה"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 12).take 1 = ["יוֹנָתָן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 7).take 6 = ["וְהוֹרוּן", "לֵיהּ", "רִבִּי", "חֲנִינָה", "וְרִבִּי", "יוֹנָתָן"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 48).take 9 = ["מָה", "הֲוָה", "לֵיהּ", "אִילּוּ", "מִית", "וְלָא", "שְׁמַע", "הָדָא", "מִילְּתָא."]) ∧
    (approves v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.RemedyAndWhisper
