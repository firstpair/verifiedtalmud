import VerifiedTalmud.Catalog
/-! 78b:5–7. Only shoes: one would not say they were put on yesterday, since, as Shmuel says, sleeping in shoes is a taste of death. The first flag marks what the child needs to grow, as Abaye’s mother taught and Rabba practised, the second that onlookers would see it done today. -/
namespace Talmud.ChildrenOnYomKippur
open Catalog

def paragraph5 : List String := ["תנו", "רבנן", "תינוקות", "מותרין", "בכולן", "חוץ", "מנעילת", "הסנדל", "מאי", "שנא", "נעילת", "הסנדל", "דאמרי", "אינשי", "עבדו", "ליה", "הנך", "נמי", "אמרי", "אינשי", "עבדו", "ליה", "רחיצה", "וסיכה", "אימר", "מאתמול", "עבדי", "ליה"]
def paragraph6 : List String := ["סנדל", "נמי", "אימר", "מאתמול", "עבדי", "ליה", "סנדל", "לא", "אפשר", "דמאתמול", "עבדי", "ליה", "דאמר", "שמואל", "האי", "מאן", "דבעי", "למיטעם", "טעמא", "דמיתותא", "ליסיים", "מסאני", "וליגני"]
def paragraph7 : List String := ["והא", "מותרין", "לכתחלה", "קתני", "אלא", "הנך", "דלאו", "רביתייהו", "גזרו", "בהו", "רבנן", "הנך", "דרביתייהו", "הוא", "לא", "גזרו", "בהו", "רבנן", "דאמר", "אביי", "אמרה", "לי", "אם", "רביתיה", "דינוקא", "מיא", "חמימי", "ומשחא", "גדל", "פורתא", "ביעתא", "בכותחא", "גדל", "פורתא", "תבורי", "מאני", "כי", "הא", "דרבה", "זבין", "להו", "מאני", "גזיזי", "דפחרא", "לבניה", "ומתברי", "להו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev childMay (forGrowth seenAsDoneToday : Bool) := forGrowth || !seenAsDoneToday

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 40).take 3 = ["דאמר", "שמואל", "האי"]) else
  if p = «abaye» then decide ((words.drop 69).take 3 = ["דאמר", "אביי", "אמרה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 89).take 2 = ["דרבה", "זבין"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 3 = ["חוץ", "מנעילת", "הסנדל"]) ∧
    (childMay false true = false ∧ childMay false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 62).take 5 = ["הנך", "דרביתייהו", "הוא", "לא", "גזרו"]) ∧
    (childMay true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ChildrenOnYomKippur
