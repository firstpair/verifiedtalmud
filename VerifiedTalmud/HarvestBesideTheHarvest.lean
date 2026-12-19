import VerifiedTalmud.Catalog
/-! 7:6:2. The preceding dispute of Rabbi Eliezer and Rabbi Akiva concerns gleanings in an entire vineyard. For the analogy here test only the need for an actual vintage alongside the grapes under consideration. In the example an animal’s consumption does not supply the human harvesting condition. Proximity alone cannot do so. -/
namespace Talmud.HarvestBesideTheHarvest
open Catalog

def words : List String := ["הלכה:", "וְדִכְוָותָהּ", "אִם", "אֵין", "בָּצִיר", "אֵין", "פֶּרֶט", "עַד", "שֶׁיְּהֵא", "בָּצִיר", "בְּצַד", "הַבָּצִיר.", "אֲכָלָתָן", "חַיָּה", "לֹא."]

def context7s6p1 : List String := ["משנה:", "כֶּרֶם", "שֶׁכּוּלּוֹ", "עוֹלֵלוֹת", "רִבִּי", "אֱלִעֶזֶר", "אוֹמֵר", "לְבַעַל", "הַבַּיִת", "וְרִבִּי", "עֲקִיבָא", "אוֹמֵר", "לָעֲנִיִים.", "אָמַר", "רִבִּי", "אֱלִיעֶזֶר", "כִּי", "תִבְצוֹר", "לֹא", "תְעוֹלֵל", "אִם", "אֵין", "בָּצִיר", "מְנַיִין", "עוֹלֵלוֹת", "אָמַר", "לוֹ", "רִבִּי", "עֲקִיבָא", "וְכַרְמְךָ", "לֹא", "תְעוֹלֵל", "אֲפִילוּ", "כּוּלּוֹ", "עוֹלֵלוֹת", "אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "כִּי", "תִבְצוֹר", "לֹא", "תְעוֹלֵל", "אֵין", "לָעֲנִיִים", "בְּעוֹלֵלוֹת", "קוֹדֶם", "לְבָצִיר."]
def picking (actual adjacent : Bool) := actual && adjacent
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context7s6p1.drop 9).take 4 = ["וְרִבִּי", "עֲקִיבָא", "אוֹמֵר", "לָעֲנִיִים."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context7s6p1.drop 13).take 3 = ["אָמַר", "רִבִּי", "אֱלִיעֶזֶר"]) else
  false

theorem textualCase (near : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 2).take 5 = ["אִם", "אֵין", "בָּצִיר", "אֵין", "פֶּרֶט"]) ∧
    (picking false near = false ∧ picking true near = near) := by
  refine ⟨by decide, ?_⟩
  cases near <;> decide

theorem consequence (near : Bool) :
    ((words.drop 12).take 3 = ["אֲכָלָתָן", "חַיָּה", "לֹא."]) ∧
    (picking false near = false) := by
  refine ⟨by decide, ?_⟩
  cases near <;> decide

end Talmud.HarvestBesideTheHarvest
