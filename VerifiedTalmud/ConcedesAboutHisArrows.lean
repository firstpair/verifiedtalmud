import VerifiedTalmud.Catalog
/-! 25b:13–14. The first flag records that he acts within his own property, the second that his act damages the neighbour directly. Without direct damage he need not remove the tree. Direct damage, called his arrows, must be removed even though he works on his own land. Pappei Yona’a, whose mansion shook, has no catalog entry; Rav Kahana, in whose school the rule was taught, has namesakes. -/
namespace Talmud.ConcedesAboutHisArrows
open Catalog

def paragraph13 : List String := ["רבי", "יוסי", "אומר", "אע\"פ", "שהבור", "קודמת", "לאילן", "לא", "יקוץ", "שזה", "חופר", "בתוך", "שלו", "וזה", "נוטע", "בתוך", "שלו:", "אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי", "אמר", "רב", "אשי", "כי", "הואן", "בי", "רב", "כהנא", "הוה", "אמרינן", "מודי", "ר'", "יוסי", "בגירי", "דידיה"]
def paragraph14 : List String := ["פאפי", "יונאה", "עני", "והעשיר", "הוה", "בנה", "אפדנא", "הוו", "הנך", "עצורי", "בשיבבותיה", "דכי", "הוו", "דייקי", "שומשמי", "הוה", "ניידא", "אפדניה", "אתא", "לקמיה", "דרב", "אשי", "א\"ל", "כי", "הואן", "בי", "רב", "כהנא", "הוה", "אמרינן", "מודי", "רבי", "יוסי", "בגירי", "דיליה"]

def words : List String := paragraph13 ++ paragraph14
abbrev mustRemove (onOwnLand directDamage : Bool) := directDamage || !onOwnLand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 3 = ["רבי", "יוסי", "אומר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 4 = ["רב", "יהודה", "אמר", "שמואל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 20).take 3 = ["אמר", "שמואל", "הלכה"]) else
  if p = «rav-ashi» then decide ((words.drop 25).take 4 = ["אמר", "רב", "אשי", "כי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 7 = ["שזה", "חופר", "בתוך", "שלו", "וזה", "נוטע", "בתוך"]) ∧
    (mustRemove true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 70).take 5 = ["מודי", "רבי", "יוסי", "בגירי", "דיליה"]) ∧
    (mustRemove o true = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ConcedesAboutHisArrows
