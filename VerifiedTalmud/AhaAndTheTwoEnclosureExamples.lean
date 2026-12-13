import VerifiedTalmud.Catalog
/-! 1:10:4. Classify only the explicit cases of agreement and disagreement. Equality to the boundary is left open for both a solitary occupant and a caravan. Neither example covers it. Use integral area units. To exhibit the two examples with a common separating threshold, the single occupant’s area must exceed the caravan’s by at least two units. -/
namespace Talmud.AhaAndTheTwoEnclosureExamples
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "בְשֵׁם", "רַב", "חַסְדַּיי.", "אַתְיָיא", "דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה", "בְּשִׁיטַּת", "אָבִיו", "וְחָלוּק", "עַל", "אָבִיו.", "בְּשִׁיטַּת", "אָבִיו.", "בְּיָחִיד", "יֶתֶר", "מִבֵּית", "סְאָתַיִם.", "וְחָלוּק", "עַל", "אָבִיו.", "בִּשְׁיָירָא", "פָּחוּת", "מִבֵּית", "סְאָתַיִם.", "וָהֵן", "אַשְׁכַּחְנָן", "דְּרִבִּי", "יוּדָה", "אָמַר.", "בְּיָחִיד", "יוֹתֵר", "מִבֵּית", "סְאָתַיִם", "צָרִיךְ", "שְׁתִי", "וָעֶרֶב.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "דָּמַר", "רִבִּי", "אָחָא", "תַּנָּא", "רִבִּי", "חָנִין", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רַב", "שֵׁשֶׁת.", "כְּשֵׁם", "שֶׁחֲלוּקִין", "כָּאן", "כָּךְ", "חֲלוּקִים", "בְּכִלְאַיִם.", "וְכִלְאַיִם", "לֹא", "אֲפִילוּ", "הִיא", "בֵית", "רוֹבַע."]

def agrees (single : Bool) (a limit : Nat) := single = true ∧ limit < a
def differs (single : Bool) (a limit : Nat) := single = false ∧ a < limit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-aha-b-rabbi-hanina» then decide ((words.drop 0).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 6).take 4 = ["דְּרִבִּי", "יוֹסֵי", "בֵּירִבִּי", "יוּדָה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  if p = «rav-sheshet» then decide ((words.drop 52).take 2 = ["רַב", "שֵׁשֶׁת."]) else
  false

theorem textualCase (s : Bool) (n : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 6 = ["בְּשִׁיטַּת", "אָבִיו.", "בְּיָחִיד", "יֶתֶר", "מִבֵּית", "סְאָתַיִם."] ∧
     (words.drop 21).take 7 = ["וְחָלוּק", "עַל", "אָבִיו.", "בִּשְׁיָירָא", "פָּחוּת", "מִבֵּית", "סְאָתַיִם."]) ∧
    (¬ agrees s n n ∧ ¬ differs s n n) := by
  refine ⟨by decide, ?_⟩
  simp [agrees,differs]

theorem consequence (x y : Nat) :
    (inPassage «rabbi-aha-b-rabbi-hanina» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 33).take 7 = ["בְּיָחִיד", "יוֹתֵר", "מִבֵּית", "סְאָתַיִם", "צָרִיךְ", "שְׁתִי", "וָעֶרֶב."] ∧
     (words.drop 24).take 4 = ["בִּשְׁיָירָא", "פָּחוּת", "מִבֵּית", "סְאָתַיִם."]) ∧
    ((∃ t, agrees true x t ∧ differs false y t) ↔ y+2 ≤ x) := by
  refine ⟨by decide, ?_⟩
  simp [agrees,differs]; constructor
  · rintro ⟨t,h,k⟩; omega
  · intro h; exact ⟨y+1,by omega,by omega⟩

end Talmud.AhaAndTheTwoEnclosureExamples
