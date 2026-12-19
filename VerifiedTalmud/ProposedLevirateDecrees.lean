import VerifiedTalmud.Catalog
/-! 20b:1, 20b:9, 20b:10–12, 20b:13, 20b:17. For this proposed extension of ḥalitza, separate ordinary prohibitions from those carrying excision by the possibility of valid betrothal. Under Rava’s first decree account test whether the exception might be extended beyond the command. Provisionally suppose the boundary obscure and the case common. The answers treat paternal kinship, children and coexistence as known limits. Any one such known distinction defeats the proposed confusion regardless of frequency. Admit rarity as a sufficient response for an aylonit. Applying it consistently defeats the proposed decree for the other rare cases too. Rava or alternatively Rav Ashi invokes Reish Lakish because ḥalitza offers another route. Taking the retraction to deny acquisition conflicts with the stated effective first act. -/
namespace Talmud.ProposedLevirateDecrees
open Catalog

def paragraph1 : List String := ["מסתברא", "חייבי", "לאוין", "תפסי", "בהו", "קדושין", "חייבי", "כריתות", "לא", "תפסי", "בהו", "קדושין"]
def paragraph9 : List String := ["ממזרת", "ונתינה", "מאי", "איכא", "למימר", "גזירה", "במקום", "מצוה", "אטו", "שלא", "במקום", "מצוה"]
def paragraph10 : List String := ["אלא", "מעתה", "אשת", "אחיו", "מאביו", "לא", "תתייבם", "גזירה", "משום", "אשת", "אחיו", "מאמו", "ייבום", "בנחלה", "תלא", "רחמנא", "מידע", "ידיע"]
def paragraph11 : List String := ["אשה", "שאין", "לה", "בנים", "לא", "תתייבם", "גזירה", "משום", "אשה", "שיש", "לה", "בנים", "בבנים", "תלא", "רחמנא", "מידע", "ידיע"]
def paragraph12 : List String := ["אשת", "אחיו", "שהיה", "בעולמו", "לא", "תתייבם", "גזרה", "משום", "אשת", "אחיו", "שלא", "היה", "בעולמו", "בישיבה", "תלא", "רחמנא", "מידע", "ידיע"]
def paragraph13 : List String := ["כל", "הנשים", "לא", "תתייבמנה", "גזרה", "משום", "אילונית", "לא", "שכיחא", "ממזרת", "ונתינה", "נמי", "לא", "שכיחא"]
def paragraph17 : List String := ["מיתיבי", "ואם", "בעלו", "קנו", "תיובתא:"]

def words : List String := paragraph1 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph17
def context20ap20 : List String := ["א\"ה", "חייבי", "לאוין", "נמי", "הא", "רבי", "רחמנא", "יבמתו", "ומה", "ראית"]
def context20bp8 : List String := ["אי", "הכי", "כל", "התורה", "כולה", "נמי", "עשה", "ולא", "תעשה", "הוא", "דכתיב", "והתקדשתם", "אלא", "אמר", "רבא", "גזירה", "אלמנה", "מן", "האירוסין", "אטו", "אלמנה", "מן", "הנשואין"]
def context20bp16 : List String := ["הדר", "אמר", "רבא", "ואיתימא", "רב", "אשי", "לאו", "מילתא", "היא", "דאמרי", "דאמר", "ריש", "לקיש", "כל", "מקום", "שאתה", "מוצא", "עשה", "ולא", "תעשה", "אם", "אתה", "יכול", "לקיים", "שניהם", "מוטב", "ואם", "לאו", "יבא", "עשה", "וידחה", "את", "לא", "תעשה", "הכא", "נמי", "אפשר", "בחליצה", "דמקיים", "עשה", "ולא", "תעשה"]
def context20bp15 : List String := ["תניא", "נמי", "הכי", "אם", "בעלו", "קנו", "בביאה", "ראשונה", "ואסור", "לקיימן", "בביאה", "שניה"]
def requiresRelease (effectiveBetrothal : Bool) := effectiveBetrothal
def risk (known rare : Bool) := !known && !rare
def supersede (otherRoute : Bool) := !otherRoute
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context20bp8.drop 12).take 4 = ["אלא", "אמר", "רבא", "גזירה"]) else
  if p = «rav-ashi» then decide ((context20bp16.drop 3).take 3 = ["ואיתימא", "רב", "אשי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context20bp16.drop 10).take 3 = ["דאמר", "ריש", "לקיש"]) else
  false

theorem distinction  :
    ((words.drop 6).take 6 = ["חייבי", "כריתות", "לא", "תפסי", "בהו", "קדושין"]) ∧
    (((context20ap20.drop 4).take 4 = ["הא", "רבי", "רחמנא", "יבמתו"]) ∧ (requiresRelease true ≠ requiresRelease false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem outsideDuty  :
    (inPassage «rava» = true ∧
     (words.drop 17).take 7 = ["גזירה", "במקום", "מצוה", "אטו", "שלא", "במקום", "מצוה"]) ∧
    (risk false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem obviousLimits (rare : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 36).take 4 = ["ייבום", "בנחלה", "תלא", "רחמנא"] ∧
     (words.drop 54).take 3 = ["בבנים", "תלא", "רחמנא"] ∧
     (words.drop 72).take 3 = ["בישיבה", "תלא", "רחמנא"]) ∧
    (risk true rare = false) := by
  refine ⟨by decide, ?_⟩
  cases rare <;> decide

theorem rareCases  :
    (inPassage «rava» = true ∧
     (words.drop 86).take 5 = ["ממזרת", "ונתינה", "נמי", "לא", "שכיחא"]) ∧
    (risk false true = risk true true ∧ risk false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem acquisition  :
    (inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 92).take 4 = ["ואם", "בעלו", "קנו", "תיובתא:"]) ∧
    (((context20bp15.drop 3).take 5 = ["אם", "בעלו", "קנו", "בביאה", "ראשונה"]) ∧ (supersede true ≠ true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProposedLevirateDecrees
