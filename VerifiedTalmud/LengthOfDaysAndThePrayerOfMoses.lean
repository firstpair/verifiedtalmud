import VerifiedTalmud.Catalog
/-! 111b:1–2. Fix the interpretation of length of days as patience. The prayer supplies the association with Moses in the child’s recitation at Rabba bar Sheila’s school. Test the two interpretive steps of this argument only. Do not infer an ordering of the chapters in the Psalter. -/
namespace Talmud.LengthOfDaysAndThePrayerOfMoses
open Catalog

def paragraph1 : List String := ["אמר", "לפניו", "רבש\"ע", "ולא", "כך", "אמרת", "לי", "אף", "לרשעים", "והיינו", "דכתיב", "(במדבר", "יד,", "יז)", "ועתה", "יגדל", "נא", "כח", "ה'", "כאשר", "דברת", "לאמר"]
def paragraph2 : List String := ["ר'", "חגא", "הוה", "סליק", "ואזיל", "בדרגא", "דבי", "רבה", "בר", "שילא", "שמעיה", "לההוא", "ינוקא", "דאמר", "(תהלים", "צג,", "ה)", "עדותיך", "נאמנו", "מאד", "לביתך", "נאוה", "קדש", "ה'", "לאורך", "ימים", "וסמיך", "ליה", "(תהלים", "צ,", "א)", "תפלה", "למשה", "וגו'", "אמר", "ש\"מ", "ארך", "אפים", "ראה"]

def words : List String := paragraph1 ++ paragraph2
abbrev inference (patienceReading prayerLink : Bool) := patienceReading && prayerLink

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 22).take 2 = ["ר'", "חגא"]) else
  if p = «rabba-bar-sheila» then decide ((words.drop 29).take 3 = ["רבה", "בר", "שילא"]) else
  if p = «moses» then decide ((words.drop 54).take 1 = ["למשה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «moses» = true ∧
     (words.drop 46).take 4 = ["לאורך", "ימים", "וסמיך", "ליה"] ∧
     (words.drop 53).take 3 = ["תפלה", "למשה", "וגו'"]) ∧
    (inference true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabba-bar-sheila» = true ∧
     inPassage «moses» = true ∧
     (words.drop 56).take 5 = ["אמר", "ש\"מ", "ארך", "אפים", "ראה"]) ∧
    (inference r true = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LengthOfDaysAndThePrayerOfMoses
