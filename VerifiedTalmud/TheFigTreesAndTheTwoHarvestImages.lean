import VerifiedTalmud.Catalog
/-! 7:3:14. Track whether the material described is honey. The former and present scenes both use the image of raking. The question names no speaker in this paragraph. Compare imagery alone. The anecdote supplies no date for the anonymous owner of the fig trees. -/
namespace Talmud.TheFigTreesAndTheTwoHarvestImages
open Catalog

def words : List String := ["בְּעוּן", "קוֹמוֹי", "מַהוּ", "הָדֵין", "דִּכְתִיב", "עָכְשׁוּ", "פְּרוּדוֹת", "תַּחַת", "מֶגְרְפוֹתֵיהֶם.", "אָמַר", "לוֹן", "תַּחַת", "שֶׁהָיִינוּ", "גוֹרְפִין", "דְּבַשׁ", "הֲרֵי", "אָנוּ", "גוֹרְפִין", "רַקְבּוּבִית.", "מַעֲשֶׂה", "בְּאֶחָד", "שֶׁהָיָה", "לוֹ", "שׁוּרָה", "שֶׁל", "תְּאֵינִים", "וּבָא", "וּמָצָא", "גֶדֶֶר", "שֶׁל", "דְּבַשׁ", "מַקִּיפָן."]

inductive Scene1148 where
  | earlier | now | row
  deriving DecidableEq
open Scene1148
def honey1148 : Scene1148 → Bool
  | earlier | row => true
  | now => false

theorem textualCase  :
    ((words.drop 11).take 8 = ["תַּחַת", "שֶׁהָיִינוּ", "גוֹרְפִין", "דְּבַשׁ", "הֲרֵי", "אָנוּ", "גוֹרְפִין", "רַקְבּוּבִית."]) ∧
    (honey1148 earlier = true ∧ honey1148 now = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Scene1148) :
    ((words.drop 19).take 13 = ["מַעֲשֶׂה", "בְּאֶחָד", "שֶׁהָיָה", "לוֹ", "שׁוּרָה", "שֶׁל", "תְּאֵינִים", "וּבָא", "וּמָצָא", "גֶדֶֶר", "שֶׁל", "דְּבַשׁ", "מַקִּיפָן."]) ∧
    (s ≠ row → (honey1148 s = honey1148 row ↔ s = earlier)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheFigTreesAndTheTwoHarvestImages
