import VerifiedTalmud.Catalog
/-! 8:3:24. The Sages agree with Rabbi Shimon about honey when contact was seen. In this model of exposed honey, that is the exact point of agreement. For exposed honey alone, without the reported contact, the ruling distinguishes the strict position. -/
namespace Talmud.HoneyAndVisibleContact
open Catalog

def words : List String := ["חֲמִשָּׁה", "מַשְׁקִין", "אֵין", "בָּהֶן", "מִשּׁוּם", "גִּילּוּי.", "הַצִּיר", "וְהַמּוּרִיֵיס", "וְהַחוֹמֶץ", "וְהַשֶּׁמֶן", "וְהַדְּבָשׁ.", "רִבִּי", "שִׁמְעוֹן", "אוֹסֵר", "בִּדְבָשׁ.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "שִׁמְעוֹן", "בְּשֶׁרָאוּ", "אוֹתוֹ", "נוֹקֵר.", "רִבִּי", "חִינְנָא", "בַּר", "פַּפָּא", "הֲוָות", "בְּיָדֵיהּ", "צְלוּחִית", "דִּדְבָשׁ", "מִיגַּלִּיָּא.", "לֹא", "אִסְפַּק", "מִישְׁאוֹל", "עַד", "דְּפַעְפָּעַת", "בְּיָדֵיהּ."]

def barred (strict contact : Bool) := strict || contact

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 11 = ["רִבִּי", "שִׁמְעוֹן", "אוֹסֵר", "בִּדְבָשׁ.", "מוֹדִין", "חֲכָמִים", "לְרִבִּי", "שִׁמְעוֹן", "בְּשֶׁרָאוּ", "אוֹתוֹ", "נוֹקֵר."]) ∧
    (barred true c = barred false c ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["חֲמִשָּׁה", "מַשְׁקִין", "אֵין", "בָּהֶן", "מִשּׁוּם", "גִּילּוּי."] ∧
     (words.drop 10).take 1 = ["וְהַדְּבָשׁ."]) ∧
    (barred s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HoneyAndVisibleContact
