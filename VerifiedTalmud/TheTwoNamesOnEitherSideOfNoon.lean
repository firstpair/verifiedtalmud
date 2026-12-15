import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111b:7–8. Count the figures addressed in the story only. The first addresses one of sixty. Under the stated upper bound only sixty leaves no gap. The account distinguishes Ketev Meriri before noon from Ketev Yashud Tzaharayim afterward. Exact noon is outside these alternatives. -/
namespace Talmud.TheTwoNamesOnEitherSideOfNoon
open Catalog

def paragraph7 : List String := ["ההוא", "בר", "קשא", "דמתא", "דאזיל", "וקאי", "גבי", "זרדתא", "דהוה", "סמיך", "למתא", "עלו", "ביה", "שיתין", "שידי", "ואיסתכן", "אתא", "לההוא", "מרבנן", "דלא", "ידע", "דזרדתא", "דשיתין", "שידי", "היא", "כתב", "לה", "קמיע", "לחדא", "שידא", "שמע", "דתלו", "חינגא", "בגוויה", "וקא", "משרו", "הכי", "סודריה", "דמר", "כי", "צורבא", "מרבנן", "בדיקנא", "ביה", "במר", "דלא", "ידע", "ברוך", "אתא", "ההוא", "מרבנן", "דידע", "דזרדתא", "שיתין", "שידי", "הוה", "כתב", "לה", "קמיעא", "דשיתין", "שידי", "שמע", "דקא", "אמרו", "פנו", "מנייכו", "מהכא"]
def paragraph8 : List String := ["קטב", "מרירי", "תרי", "קטבי", "הוו", "חד", "מקמי", "טיהרא", "וחד", "מבתר", "טיהרא", "דמקמי", "טיהרא", "קטב", "מרירי", "שמו", "ומיחזי", "בי", "כדא", "דכמכא", "והדר", "ביה", "בחשא", "דבתר", "טיהרא", "(תהלים", "צא,", "ו)", "קטב", "ישוד", "צהרים", "שמו", "ומיחזי", "בי", "קרנא", "דעיזא", "והדר", "ביה", "כנפיא"]

def words : List String := paragraph7 ++ paragraph8
abbrev figure (afterNoon : Bool) := if afterNoon then «ketev-yashud-tzaharayim» else «ketev-meriri»
abbrev unaddressed (number : Nat) := 60 - number

def inPassage (p : Person) : Bool :=
  if p = «ketev-meriri» then decide ((words.drop 80).take 2 = ["קטב", "מרירי"]) else
  if p = «ketev-yashud-tzaharayim» then decide ((words.drop 95).take 3 = ["קטב", "ישוד", "צהרים"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «ketev-meriri» = true ∧
     inPassage «ketev-yashud-tzaharayim» = true ∧
     (words.drop 11).take 4 = ["עלו", "ביה", "שיתין", "שידי"] ∧
     (words.drop 27).take 3 = ["קמיע", "לחדא", "שידא"] ∧
     (words.drop 58).take 3 = ["קמיעא", "דשיתין", "שידי"]) ∧
    (unaddressed 1 = 59 ∧ (n ≤ 60 → (unaddressed n = 0 ↔ n = 60))) := by
  refine ⟨by decide, ?_⟩
  unfold unaddressed
  omega

theorem consequence (a b : Bool) :
    (inPassage «ketev-meriri» = true ∧
     inPassage «ketev-yashud-tzaharayim» = true ∧
     (words.drop 72).take 6 = ["חד", "מקמי", "טיהרא", "וחד", "מבתר", "טיהרא"] ∧
     (words.drop 78).take 5 = ["דמקמי", "טיהרא", "קטב", "מרירי", "שמו"] ∧
     (words.drop 95).take 4 = ["קטב", "ישוד", "צהרים", "שמו"]) ∧
    ((figure a = figure b ↔ a = b) ∧ figure false = «ketev-meriri» ∧ figure true = «ketev-yashud-tzaharayim») := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheTwoNamesOnEitherSideOfNoon
