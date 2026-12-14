import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:4:13. Zenobia answered the envoys with a taunt; then a Saracen arrived with news of a killing, and the captive escaped. The Rabbi Shmuel who went with Rabbi Immi is not identified. -/
namespace Talmud.CaptiveAtSafsufa
open Catalog

def words : List String := ["זְעִיר", "בַּר", "חִינְנָא", "אִיתְצַיִד", "בְּסַפְסוּפָא.", "סְלַק", "רִבִּי", "אִימִּי", "וְרִבִּי", "שְׁמוּאֵל", "מְפַיְיסָה", "עֲלוֹי.", "אָמְרָה", "לְהוֹן", "זְנֹבִּיָּה", "מַלְכְּותָא", "יְלִיף", "הוּא", "בָּרְיֵיכוֹן", "עֲבַד", "לְכוֹן", "נִיסִּין", "מְעַשִּׂיקִין", "בֵּיהּ.", "עָלַל", "חַד", "סַרָקַיי", "טְעִין", "חַד", "סַפְסֵר.", "אָמַר", "לוֹן", "בְּהָדָא", "סַפְסֵירָא", "קְטַל", "בַּר", "נִיצּוֹר", "לָאָחוֹי.", "וְאִישְׁתֵּיזִיב", "זְעִיר", "בַּר", "חִינְנָא."]

abbrev saved (pleaAccepted rulerDistracted : Bool) := pleaAccepted || rulerDistracted
def captive : Person := «zeira-b-hinena»
def envoy : Person := «rabbi-ammi»

def inPassage (p : Person) : Bool :=
  if p = «zeira-b-hinena» then decide ((words.drop 0).take 4 = ["זְעִיר", "בַּר", "חִינְנָא", "אִיתְצַיִד"]) else
  if p = «rabbi-ammi» then decide ((words.drop 6).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «zeira-b-hinena» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 38).take 3 = ["וְאִישְׁתֵּיזִיב", "זְעִיר", "בַּר"]) ∧
    (saved false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «zeira-b-hinena» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 5).take 5 = ["סְלַק", "רִבִּי", "אִימִּי", "וְרִבִּי", "שְׁמוּאֵל"]) ∧
    (captive = «zeira-b-hinena» ∧ envoy = «rabbi-ammi») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaptiveAtSafsufa
