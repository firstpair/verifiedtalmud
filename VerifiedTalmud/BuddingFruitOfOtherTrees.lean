import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 52b:10–11. The first flag selects Rabbi Yosei’s view, the second marks ripened fruit. Rabbi Yosei counts even the bud; the Rabbis differ. The first flag marks grapes, the second records the concession his cited mishna shows for other trees. If that concession holds, the Rabbis disagree only about grapes. -/
namespace Talmud.BuddingFruitOfOtherTrees
open Catalog

def paragraph10 : List String := ["ושומר", "לפירי", "אימת", "הוה", "בכופרי", "וקא", "קרי", "להו", "פירי", "ר\"נ", "דאמר", "כר'", "יוסי", "דתנן", "רבי", "יוסי", "אומר", "סמדר", "אסור", "מפני", "שהוא", "פירי", "ופליגי", "רבנן", "עליה"]
def paragraph11 : List String := ["מתקיף", "לה", "רב", "שימי", "מנהרדעא", "ומי", "פליגי", "רבנן", "עליה", "דרבי", "יוסי", "בשאר", "אילנות", "והא", "תנן", "מאימתי", "אין", "קוצצין", "את", "האילנות", "בשביעית", "ב\"ש", "אומרים", "כל", "האילנות", "משיוציאו", "וב\"ה", "אומרים", "החרובין", "משישרשרו", "והגפנים"]

def words : List String := paragraph10 ++ paragraph11
abbrev countsAsFruit (yose ripe : Bool) := yose || ripe
abbrev rabbisDisagree (grapes otherTreesConceded : Bool) := grapes || !otherTreesConceded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 14).take 4 = ["רבי", "יוסי", "אומר", "סמדר"]) else
  if p = «rav-shimi-of-nehardea» then decide ((words.drop 27).take 3 = ["רב", "שימי", "מנהרדעא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 14).take 8 = ["רבי", "יוסי", "אומר", "סמדר", "אסור", "מפני", "שהוא", "פירי"]) ∧
    (countsAsFruit true r = true ∧ (countsAsFruit false r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 30).take 8 = ["ומי", "פליגי", "רבנן", "עליה", "דרבי", "יוסי", "בשאר", "אילנות"]) ∧
    (rabbisDisagree g true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BuddingFruitOfOtherTrees
