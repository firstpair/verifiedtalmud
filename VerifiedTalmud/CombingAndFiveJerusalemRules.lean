import VerifiedTalmud.Catalog
/-! 82b:1, 82b:11–12, 82b:13, 82b:14–15. The preceding answer identifies inspection for a barrier as the baseline. Test the incremental requirement of combing separately from whether a barrier actually exists. Within the final five provisions classify the dump by creeping creatures and the kiln by smoke. Verify uniqueness of the rules corresponding to both stated reasons. Apply the earlier exception only to the garden provision, which the explanation connects with odor. Restrict the exception to the gardens dating from the early prophets. Poultry is connected with the protection of sacred offerings. The overnight restriction on a corpse is transmitted without a parallel physical explanation. -/
namespace Talmud.CombingAndFiveJerusalemRules
open Catalog

def paragraph1 : List String := ["ואתא", "איהו", "תיקן", "חפיפה:"]
def paragraph11 : List String := ["ואין", "עושין", "בה", "אשפתות", "משום", "שקצים"]
def paragraph12 : List String := ["ואין", "עושין", "בה", "כבשונות", "משום", "קוטרא"]
def paragraph13 : List String := ["ואין", "עושין", "בה", "גנות", "ופרדסין", "משום", "סירחא"]
def paragraph14 : List String := ["ואין", "מגדלין", "בה", "תרנגולין", "משום", "קדשים"]
def paragraph15 : List String := ["ואין", "מלינין", "בה", "את", "המת", "גמרא:"]
def context82ap3 : List String := ["עשרה", "תקנות", "תיקן", "עזרא", "שקורין", "במנחה", "בשבת", "וקורין", "בשני", "ובחמישי", "ודנין", "בשני", "ובחמישי", "ומכבסים", "בחמישי", "בשבת", "ואוכלין", "שום", "בערב", "שבת", "ושתהא", "אשה", "משכמת", "ואופה", "ושתהא", "אשה", "חוגרת", "בסינר", "ושתהא", "אשה", "חופפת", "וטובלת", "ושיהו", "רוכלין", "מחזירין", "בעיירות", "ותיקן", "טבילה", "לבעלי", "קריין:"]
def context82ap16 : List String := ["אמרי", "דאורייתא", "לעיוני", "דלמא", "מיקטר", "אי", "נמי", "מאוס", "מידי", "משום", "חציצה"]
def context82bp4 : List String := ["עשרה", "דברים", "נאמרו", "בירושלים", "אין", "הבית", "חלוט", "בה", "ואינה", "מביאה", "עגלה", "ערופה", "ואינה", "נעשית", "עיר", "הנדחת"]
def context82bp5 : List String := ["ואינה", "מטמאה", "בנגעים", "ואין", "מוציאין", "בה", "זיזין", "וגזוזטראות", "ואין", "עושין", "בה", "אשפתות", "ואין", "עושין", "בה", "כבשונות", "ואין", "עושין", "בה", "גנות", "ופרדסות", "חוץ", "מגנות", "וורדין", "שהיו", "מימות", "נביאים", "הראשונים", "ואין", "מגדלים", "בה", "תרנגולין", "ואין", "מלינין", "בה", "את", "המת"]
def words : List String := paragraph1 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15

inductive Rule where
  | refuse | kiln | garden | poultry | overnight
  deriving DecidableEq
inductive Ground where
  | creatures | smoke | odor | offerings | tradition
  deriving DecidableEq
def reason : Rule → Ground
  | .refuse => .creatures
  | .kiln => .smoke
  | .garden => .odor
  | .poultry => .offerings
  | .overnight => .tradition
def barred (r : Rule) (ancientRoses : Bool) := !(decide (r = .garden) && ancientRoses)
def prepared (ordinance inspected combed : Bool) := inspected && (!ordinance || combed)

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((context82ap3.drop 0).take 4 = ["עשרה", "תקנות", "תיקן", "עזרא"]) else
  false

theorem addition (inspected combed : Bool) :
    (inPassage «ezra» = true ∧
     (context82ap16.drop 1).take 2 = ["דאורייתא", "לעיוני"] ∧
     (words.drop 0).take 4 = ["ואתא", "איהו", "תיקן", "חפיפה:"]) ∧
    (prepared true inspected combed ≠ prepared false inspected combed ↔ inspected = true ∧ combed = false) := by
  refine ⟨by decide, ?_⟩
  cases inspected <;> cases combed <;> decide

theorem twoReasons (r : Rule) :
    ((context82bp4.drop 0).take 4 = ["עשרה", "דברים", "נאמרו", "בירושלים"] ∧
     (words.drop 4).take 6 = ["ואין", "עושין", "בה", "אשפתות", "משום", "שקצים"] ∧
     (words.drop 10).take 6 = ["ואין", "עושין", "בה", "כבשונות", "משום", "קוטרא"]) ∧
    ((reason r = .creatures ↔ r = .refuse) ∧ (reason r = .smoke ↔ r = .kiln)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem roses (r : Rule) :
    ((context82bp5.drop 21).take 7 = ["חוץ", "מגנות", "וורדין", "שהיו", "מימות", "נביאים", "הראשונים"] ∧
     (words.drop 16).take 7 = ["ואין", "עושין", "בה", "גנות", "ופרדסין", "משום", "סירחא"]) ∧
    (barred r false = true ∧ (barred r true = false ↔ reason r = .odor)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem lastTwo (r : Rule) :
    ((context82bp4.drop 0).take 4 = ["עשרה", "דברים", "נאמרו", "בירושלים"] ∧
     (words.drop 23).take 6 = ["ואין", "מגדלין", "בה", "תרנגולין", "משום", "קדשים"] ∧
     (words.drop 29).take 6 = ["ואין", "מלינין", "בה", "את", "המת", "גמרא:"]) ∧
    ((reason r = .tradition ↔ r = .overnight) ∧ (reason r = .offerings ↔ r = .poultry)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CombingAndFiveJerusalemRules
