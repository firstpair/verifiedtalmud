import VerifiedTalmud.Catalog
/-! 8b:12. Compare the analogy from the vessel with entry into a house. Protecting the cleared interval matters exactly when there is both an earlier contact and a later finding. This is a model of the passage’s ritual categories. Rav Shmuel bar Yitzḥak teaches before Rav Huna. On Rava’s alternative, no retroactive effect is compatible with either answer on hair and garments. The next verse supplies a separate bodily criterion. -/
namespace Talmud.PurityFromAnEarlierEntry
open Catalog

def words : List String := ["ה\"נ", "טהור", "[השתא", "מלטמא", "בביאה", "למפרע]"]
def context8bp9 : List String := ["מנהני", "מילי", "דתני", "רב", "שמואל", "בר", "יצחק", "קמיה", "דרב", "הונא", "(ויקרא", "יג,", "ו)", "וטהרו", "הכהן", "מספחת", "היא", "וכבס", "בגדיו", "וטהר", "טהור", "מפריעה", "ופרימה", "דמעיקרא"]
def context8bp10 : List String := ["א\"ל", "רבא", "אלא", "מעתה", "גבי", "זב", "דכתיב", "(ויקרא", "טו,", "יג)", "וכבס", "בגדיו", "וטהר", "התם", "מאי", "וטהר", "מעיקרא", "איכא"]
def context8bp11 : List String := ["אלא", "טהור", "השתא", "מלטמא", "כלי", "חרס", "בהיסט", "אע\"ג", "דהדר", "חזי", "לא", "מטמא", "למפרע"]
def context8bp13 : List String := ["אלא", "אמר", "רבא", "מהכא", "(ויקרא", "יג,", "מה)", "והצרוע", "אשר", "בו", "הנגע", "מי", "שצרעתו", "תלויה", "בגופו", "יצא", "זה", "שאין", "צרעתו", "תלויה", "בגופו", "אלא", "בימים"]


def reachesBack (entry laterFinding protectedInterval : Bool) :=
  entry && laterFinding && !protectedInterval
def earlierDuties (bodilyBasis : Bool) := (bodilyBasis, bodilyBasis)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-yitzhak» then decide ((context8bp9.drop 3).take 4 = ["רב", "שמואל", "בר", "יצחק"]) else
  if p = «rav-huna» then decide ((context8bp9.drop 7).take 3 = ["קמיה", "דרב", "הונא"]) else
  if p = «rava» then decide ((context8bp10.drop 1).take 3 = ["רבא", "אלא", "מעתה"]) else
  false

theorem analogy (e l : Bool) :
    (inPassage «rava» = true ∧
     (context8bp11.drop 7).take 6 = ["אע\"ג", "דהדר", "חזי", "לא", "מטמא", "למפרע"] ∧
     (words.drop 1).take 5 = ["טהור", "[השתא", "מלטמא", "בביאה", "למפרע]"]) ∧
    (reachesBack e l false ≠ reachesBack e l true ↔ e = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

theorem otherSource (e l : Bool) :
    (inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     (context8bp9.drop 20).take 4 = ["טהור", "מפריעה", "ופרימה", "דמעיקרא"] ∧
     (context8bp13.drop 11).take 4 = ["מי", "שצרעתו", "תלויה", "בגופו"] ∧
     (words.drop 0).take 2 = ["ה\"נ", "טהור"]) ∧
    (reachesBack e l true = false ∧ earlierDuties true ≠ earlierDuties false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.PurityFromAnEarlierEntry
