import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:4:2. Ḥanania reports Yoḥanan’s reasoning. Compare an owner willing to dismantle regardless of rebuilding with one who will act only with permission to rebuild. Track only whether this leaning wall remains in place. Treat the two responses to permission as exhaustive within the example. -/
namespace Talmud.PermissionToRebuildTheWall
open Catalog

def words : List String := ["הלכה:", "נִיחָא", "כוּלְּהֹן.", "אֲבָנִים.", "כְּהָדָא.", "אִם", "הָיָה", "כּוֹתְלוֹ", "גוֹהֶה", "סוֹתְרוֹ", "וּבוֹנֶהוּ.", "וְיִסְתּוֹר", "וְלֹא", "יִבְנֶה.", "רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הִתִּירוּ", "סוֹפוֹ", "מִפְּנֵי", "תְחִילָּתוֹ.", "שֶׁאִם", "אוֹמֵר", "אַתְּ", "לוֹ", "שֶׁלֹּא", "יִבְנֶה", "אַף", "הוּא", "אֵינוֹ", "סוֹתְרוֹ.", "וְנִמְצָא", "בָּא", "לִידֵי", "סַכָּנָה."]


def removed (willing rebuild : Bool) := willing || rebuild
def remains (leaning willing rebuild : Bool) := leaning && !removed willing rebuild

def inPassage (p : Person) : Bool :=
  if p = «hanania-sloping-wall» then decide ((words.drop 14).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 16).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem deterrence (w : Bool) :
    (inPassage «hanania-sloping-wall» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 9 = ["רִבִּי", "חֲנַנְיָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הִתִּירוּ", "סוֹפוֹ", "מִפְּנֵי", "תְחִילָּתוֹ."] ∧
     (words.drop 23).take 10 = ["שֶׁאִם", "אוֹמֵר", "אַתְּ", "לוֹ", "שֶׁלֹּא", "יִבְנֶה", "אַף", "הוּא", "אֵינוֹ", "סוֹתְרוֹ."]) ∧
    (removed w true ≠ removed w false ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem bothConditions (l w : Bool) :
    (inPassage «hanania-sloping-wall» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 6 = ["אִם", "הָיָה", "כּוֹתְלוֹ", "גוֹהֶה", "סוֹתְרוֹ", "וּבוֹנֶהוּ."] ∧
     (words.drop 33).take 4 = ["וְנִמְצָא", "בָּא", "לִידֵי", "סַכָּנָה."]) ∧
    (remains l w true ≠ remains l w false ↔ l = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

end Talmud.PermissionToRebuildTheWall
