import VerifiedTalmud.Catalog
/-! 2:3:19. Use visibility as the proposed explanation for distinguishing cloth from the shard. On that account accepting a prohibition even where its basis is not recognizable matters only in the less visible case. Both readings agree for an object with a recognizable prohibition but disagree for one without. A decision on the former alone therefore cannot recover the latter, even within this two-rule comparison. -/
namespace Talmud.YirmeyahAndTheRecognizableProhibition
open Catalog

def words : List String := ["וְחֶרֶס", "אַדְרִיָינִי.", "רִבִּי", "זְעִירָה", "בְשֵׁם", "רִבִּי", "יִרְמְיָה.", "הֲלָכָה", "כְרִבִּי", "מֵאִיר.", "הָא", "דְתַנֵּי.", "חֶרֶס", "אַדְרִיָינִי", "אָסוּר", "וְאִיסּוּרוֹ", "אִיסּוּר", "הֲנָיָיה.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים.", "אֵין", "אִיסּוּרוֹ", "אִיסּוּר", "הֲנָיָיה.", "רִבִּי", "יִרְמְיָה", "בָעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "אָהֵן", "בֶּגֶד", "דְּתַנִּינָן", "הָכָא", "מָהוּ.", "וְאִיקְפִּד", "לְקוּבְלֵיהּ.", "אָמַר", "לֵיהּ.", "אֲפִילוּ", "כְּמָאן", "דָּמַר", "תַּמָּן", "מוּתָּר", "וָכָא", "אָסוּר.", "תַּמָּן", "אֵין", "אִיסּוּרוֹ", "נִיכָּר.", "בְּרַם", "הָכָא", "אִיסּוּרוֹ", "נִיכָּר.", "וּמַהוּ", "לִסְמוֹךְ", "בּוֹ", "אֶת", "הַמִּיטָּה.", "רִבִּי", "לָעְזָר", "אָמַר.", "מוּתָּר.", "וְרִבִּי", "יוֹחָנָן", "אָמַר.", "אָסוּר."]

def forbids (strict visible : Bool) := strict || visible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 5).take 2 = ["רִבִּי", "יִרְמְיָה."]) else
  if p = «rabbi-meir» then decide ((words.drop 8).take 2 = ["כְרִבִּי", "מֵאִיר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 66).take 2 = ["וְרִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."] ∧
     (words.drop 21).take 6 = ["וַחֲכָמִים", "אוֹמְרִים.", "אֵין", "אִיסּוּרוֹ", "אִיסּוּר", "הֲנָיָיה."] ∧
     (words.drop 49).take 8 = ["תַּמָּן", "אֵין", "אִיסּוּרוֹ", "נִיכָּר.", "בְּרַם", "הָכָא", "אִיסּוּרוֹ", "נִיכָּר."]) ∧
    (forbids true v ≠ forbids false v ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 7 = ["אֲפִילוּ", "כְּמָאן", "דָּמַר", "תַּמָּן", "מוּתָּר", "וָכָא", "אָסוּר."] ∧
     (words.drop 57).take 5 = ["וּמַהוּ", "לִסְמוֹךְ", "בּוֹ", "אֶת", "הַמִּיטָּה."]) ∧
    (¬ ∃ f : Bool → Bool, ∀ s, f (forbids s true) = forbids s false) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.YirmeyahAndTheRecognizableProhibition
