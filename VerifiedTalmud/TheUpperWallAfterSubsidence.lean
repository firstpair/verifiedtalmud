import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 25a:19. Rabba bar bar Ḥana asks about sinking lower walls. The property comparison reported by Yirmeya Bira’a from Rav Yehuda requires improvement at the act. Delayed effect can still give a boundary for Shabbat. Use Rav Naḥman’s distinction and the qualification that follows it. In this case recognition for throwing can remain while permission to carry is withheld for intentional construction. -/
namespace Talmud.TheUpperWallAfterSubsidence
open Catalog

def words : List String := ["ואלא", "לענין", "שבת", "הוי", "מחיצה", "הנעשה", "בשבת"]
def context25ap16 : List String := ["בעי", "רבה", "בר", "בר", "חנה", "נבלעו", "מחיצות", "התחתונות", "והעליונות", "קיימות", "מהו"]
def context25ap17 : List String := ["למאי", "אי", "לנכסי", "הגר", "היינו", "דירמיה", "ביראה", "דאמר", "ירמיה", "ביראה", "אמר", "רב", "יהודה", "האי", "מאן", "דשדא", "ליפתא", "אפילא", "דארעא", "דגר", "ואתא", "ישראל", "אחרינא", "רפק", "בה", "פורתא", "בתרא", "קני", "קמא", "לא", "קני"]
def context25ap21 : List String := ["לאו", "איתמר", "עלה", "אמר", "רב", "נחמן", "לא", "שנו", "אלא", "לזרוק", "אבל", "לטלטל", "אסור"]
def context25ap20 : List String := ["ותניא", "כל", "מחיצה", "הנעשה", "בשבת", "בין", "בשוגג", "בין", "במזיד", "שמה", "מחיצה"]
def context25ap22 : List String := ["כי", "איתמר", "דרב", "נחמן", "אמזיד", "איתמר"]


def acquisition (act improvesAtOnce : Bool) := act && improvesAtOnce
def effects (wall intentional : Bool) := (wall,wall && !intentional)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((context25ap16.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «yirmeya-biraa» then decide ((context25ap17.drop 7).take 3 = ["דאמר", "ירמיה", "ביראה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context25ap17.drop 10).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context25ap21.drop 3).take 3 = ["אמר", "רב", "נחמן"]) else
  false

theorem domains (i : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «yirmeya-biraa» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (context25ap20.drop 5).take 6 = ["בין", "בשוגג", "בין", "במזיד", "שמה", "מחיצה"] ∧
     (words.drop 0).take 7 = ["ואלא", "לענין", "שבת", "הוי", "מחיצה", "הנעשה", "בשבת"]) ∧
    (acquisition true false = false ∧ (effects true i).1 = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem penalty (w i : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (context25ap20.drop 5).take 6 = ["בין", "בשוגג", "בין", "במזיד", "שמה", "מחיצה"] ∧
     (context25ap22.drop 4).take 2 = ["אמזיד", "איתמר"] ∧
     (words.drop 3).take 4 = ["הוי", "מחיצה", "הנעשה", "בשבת"]) ∧
    (effects w i = (true,false) ↔ w = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.TheUpperWallAfterSubsidence
