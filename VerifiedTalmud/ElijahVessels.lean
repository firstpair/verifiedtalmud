import VerifiedTalmud.Catalog
/-! 2:9:1. Compare the two pairs of materials for lost vessels. -/
namespace Talmud.ElijahVessels
open Catalog

def words : List String := ["משנה:", "מָצָא", "סְפָרִים", "קוֹרֵא", "בָהֶן", "אַחַת", "לִשְׁלֹשִׁים", "יוֹם", "וְאִם", "אֵינוֹ", "יוֹדֵעַ", "לִקְרוֹת", "גּוֹלְלָן.", "אֲבָל", "לֹא", "יִלְמוֹד", "בָּהֶן", "בַּתְּחִילָּה", "וְלֹא", "יִקְרָא", "אַחֵר", "עִמּוֹ.", "מָצָא", "כְּסוּת", "מְנַעֲרָהּ", "אַחַת", "לִשְׁלֹשִׁים", "יוֹם", "וְשׁוֹטְחָהּ", "לְצָרְכָּהּ", "אֲבָל", "לֹא", "לִכְבוֹדוֹ.", "כְּלֵי", "כֶסֶף", "וּכְלֵי", "נְחוֹשֶׁת", "מִשְׁתַּמֵּשׁ", "בָּהֶן", "לְצָרְכָן", "אֲבָל", "לֹא", "לְשָׁחֳקָן.", "כְּלֵי", "זָהָב", "וּכְלֵי", "זְכוּכִית", "לֹא", "יִגַּע", "בָּהֶן", "עַד", "שֶׁיָּבוֹא", "אֵלִיָּהוּ."]

def waitFor (p : Person) := if p = «elijah» then [words[44]!,words[46]!] else []
def upkeep := [words[34]!,words[36]!]
theorem distinction : waitFor «elijah» = ["זָהָב","זְכוּכִית"] ∧ upkeep = ["כֶסֶף","נְחוֹשֶׁת"] ∧
    words.drop 50 = ["עַד","שֶׁיָּבוֹא","אֵלִיָּהוּ."] := by decide
theorem separate (x : String) (h : x ∈ waitFor «elijah») : x ∉ upkeep := by
  rw [distinction.1] at h
  rw [distinction.2.1]
  simp at h
  rcases h with rfl | rfl <;> decide

end Talmud.ElijahVessels
