import VerifiedTalmud.Catalog
/-! 9:15:1. The Hebrew names Vespasian and Titus. The accompanying English renders the second name Quietus. Keep the Hebrew attribution and distinguish the two crown clauses. Both sides concern a bride in a litter inside the city. The repeated four-word object limits the reversal to this clause. -/
namespace Talmud.TheWeddingDecreesAndTheLaterPermission
open Catalog

def words : List String := ["משנה:", "בְּפוֹלֶמוֹס", "שֶׁלְּאֶסְפַּסְיָנוּס", "גָּזְרוּ", "עַל", "עַטְרוֹת", "חֲתָנִים", "וְעַל", "הָאֵרוּס.", "בְּפוֹלֶמוֹס", "שֶׁלְּטִיטוּס", "גָּזְרוּ", "עַל", "עַטְרוֹת", "כַּלּוֹת", "וְשֶׁלֹּא", "יְלַמֵּד", "אָדָם", "אֶת", "בְּנוֹ", "יְוָנִית.", "בְּפוֹלֶמוֹס", "הָאַחֲרוֹן", "גָּזְרוּ", "שֶׁלֹּא", "תֵצֵא", "כַּלָּה", "בָּאַפִּרְיוֹן", "בְּתוֹךְ", "הָעִיר.", "וְרַבּוֹתֵינוּ", "הִתִּירוּ", "שֶׁתֵּצֵא", "כַּלָּה", "בָּאַפִּרְיוֹן", "בְּתוֹךְ", "הָעִיר."]

abbrev war71 := words.splitOn "בְּפוֹלֶמוֹס"

def inPassage (p : Person) : Bool :=
  if p = «aspasyanos» then decide ((words.drop 2).take 1 = ["שֶׁלְּאֶסְפַּסְיָנוּס"]) else
  if p = «titus» then decide ((words.drop 10).take 1 = ["שֶׁלְּטִיטוּס"]) else
  false

theorem textualCase  :
    (inPassage «aspasyanos» = true ∧
     inPassage «titus» = true ∧
     (words.drop 1).take 6 = ["בְּפוֹלֶמוֹס", "שֶׁלְּאֶסְפַּסְיָנוּס", "גָּזְרוּ", "עַל", "עַטְרוֹת", "חֲתָנִים"] ∧
     (words.drop 9).take 6 = ["בְּפוֹלֶמוֹס", "שֶׁלְּטִיטוּס", "גָּזְרוּ", "עַל", "עַטְרוֹת", "כַּלּוֹת"]) ∧
    (war71.length = 4 ∧ war71[1]![4]? = some "חֲתָנִים" ∧ war71[2]![4]? = some "כַּלּוֹת") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «aspasyanos» = true ∧
     inPassage «titus» = true ∧
     (words.drop 24).take 6 = ["שֶׁלֹּא", "תֵצֵא", "כַּלָּה", "בָּאַפִּרְיוֹן", "בְּתוֹךְ", "הָעִיר."] ∧
     (words.drop 30).take 7 = ["וְרַבּוֹתֵינוּ", "הִתִּירוּ", "שֶׁתֵּצֵא", "כַּלָּה", "בָּאַפִּרְיוֹן", "בְּתוֹךְ", "הָעִיר."]) ∧
    ((war71[3]!.drop 4).take 4 = war71[3]!.drop 11 ∧ (war71[3]!.drop 11).length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWeddingDecreesAndTheLaterPermission
