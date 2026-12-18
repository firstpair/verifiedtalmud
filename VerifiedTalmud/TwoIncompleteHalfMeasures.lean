import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:1:4. Taking one olive as twice a common half measure, two portions each no larger than half reach the full quantity only if both are complete. This isolates the quantity issue in the discussion of Reish Lakish. In the setting of intended completion, the exact additional quantity needed for a whole olive is the sum of the two shortfalls. This arithmetic leaves the separate question of intention open. -/
namespace Talmud.TwoIncompleteHalfMeasures
open Catalog

def words : List String := ["אָמַר", "אֲנִי", "פּוֹרֵשׁ", "מִכְּזַיִת", "וְאֵינִי", "פּוֹרֵשׁ", "מִכַּחֲצִי", "זַיִת.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "נַעֲשֶׂה", "כְאוֹכֵל", "חֲצִי", "זַיִת", "בְּשׁוֹגֵג", "וַחֲצִי", "זַיִת", "בְּמֵזִיד.", "וְאִין", "יִסְבּוֹר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "כְרִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ", "דְּרִבִּי", "שִׁמְעוֹן", "בֵּן", "לָקִישׁ", "אָמַר", "אָכַל", "חֲצִי", "זַיִת", "בְּהֶעֱלֵם", "אֶחָד", "פָּטוּר.", "וְהָכָא", "אָכַל", "שְׁנֵי", "חֲצָאֵי", "זֵתִין", "וְחָסֵר", "כָּל", "שֶׁהוּא", "פָּטוּר.", "מוֹדֵי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּאִיסּוּרֵי", "הֲנָיָיה", "וּמוֹדֵי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּיוֹם", "הַכִּפּוּרִים", "וּמוֹדֵה", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּעָתִיד", "לְהַשְׁלִים."]

def reaches (half a b : Nat) := 2*half ≤ a+b

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 52).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 8).take 5 = ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (h a b : Nat) :
    (participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 36).take 6 = ["אָכַל", "חֲצִי", "זַיִת", "בְּהֶעֱלֵם", "אֶחָד", "פָּטוּר."] ∧
     (words.drop 42).take 9 = ["וְהָכָא", "אָכַל", "שְׁנֵי", "חֲצָאֵי", "זֵתִין", "וְחָסֵר", "כָּל", "שֶׁהוּא", "פָּטוּר."]) ∧
    (a ≤ h → b ≤ h → (reaches h a b ↔ a = h ∧ b = h))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem consequence (h a b x : Nat) :
    (participant «rebbi-abun-b-rebbi-hiyya» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 47).take 4 = ["וְחָסֵר", "כָּל", "שֶׁהוּא", "פָּטוּר."] ∧
     (words.drop 65).take 7 = ["וּמוֹדֵה", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּעָתִיד", "לְהַשְׁלִים."]) ∧
    (a ≤ h → b ≤ h → (reaches h a (b+x) ↔ (h-a)+(h-b) ≤ x))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

end Talmud.TwoIncompleteHalfMeasures
