import VerifiedTalmud.Catalog
/-! 42b:6, 42b:7, 42b:8. For access solely to ownerless fruit, compare a rule allowing necessary entry with a blanket bar. Model fruit within the plot and whether it can be reached from outside. In the boundary case entry is unnecessary. Model the precaution as barring even entry that would otherwise be needed. The difference is visible only away from accessible fruit. Rabbi Yosei bar Ḥanina reads reciprocal vows. Abaye supplies a precaution against the prohibited direction. Under a one-sided vow the precaution changes the answer. -/
namespace Talmud.AccessToTheSeventhYearField
open Catalog

def paragraph6 : List String := ["ובשביעית", "אין", "יורד", "לתוך", "שדהו", "כו':", "מאי", "שנא", "דאוכל", "מן", "הנוטות", "דפירי", "דהפקירא", "אינון", "ארעא", "נמי", "אפקרה"]
def paragraph7 : List String := ["אמר", "עולא", "בעומדין", "אילנות", "על", "הגבולים", "ר'", "שמעון", "בן", "אליקים", "אמר", "גזירה", "שמא", "ישהא", "בעמידה:"]
def paragraph8 : List String := ["מתני׳", "המודר", "הנאה", "מחבירו", "לא", "ישאילנו", "ולא", "ישאל", "ממנו", "לא", "ילונו", "ולא", "ילוה", "ממנו", "ולא", "ימכור", "לו", "ולא", "יקח", "ממנו:"]
def context43ap1 : List String := ["גמ׳", "בשלמא", "לא", "ילונו", "דקא", "מהני", "ליה", "אלא", "לא", "ילוה", "הימנו", "מאי", "קא", "מהני", "ליה", "ובשלמא", "לא", "ילוה", "הימנו", "ולא", "יקח", "הימנו", "דקמיתהני", "מיניה", "אלא", "לא", "ישאל", "הימנו", "מאי", "קא", "מיתהני", "מיניה"]
def context43ap2 : List String := ["א\"ר", "יוסי", "בר'", "חנינא", "כגון", "שנדרו", "הנאה", "זה", "מזה", "אביי", "אמר", "גזירה", "לשאול", "משום", "להשאיל", "וכן", "בכולהו", "גזירה:"]
def words : List String := paragraph6 ++ paragraph7 ++ paragraph8

def needed (inside overhang : Bool) := inside && !overhang
def permitted (mustEnter decree : Bool) := mustEnter && !decree
def restrictReverse (reciprocal safeguard : Bool) := reciprocal || safeguard

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 17).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-shimon-b-eliyakim» then decide ((words.drop 24).take 3 = ["שמעון", "בן", "אליקים"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context43ap2.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «abaye» then decide ((context43ap2.drop 9).take 2 = ["אביי", "אמר"]) else
  false

theorem reason (i o : Bool) :
    ((words.drop 11).take 6 = ["דפירי", "דהפקירא", "אינון", "ארעא", "נמי", "אפקרה"]) ∧
    (permitted (needed i o) false = true ↔ i = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem boundary (n : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-shimon-b-eliyakim» = true ∧
     (words.drop 19).take 4 = ["בעומדין", "אילנות", "על", "הגבולים"] ∧
     (words.drop 28).take 4 = ["גזירה", "שמא", "ישהא", "בעמידה:"]) ∧
    (permitted n false ≠ permitted n true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem reverse (m : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «abaye» = true ∧
     (context43ap1.drop 7).take 8 = ["אלא", "לא", "ילוה", "הימנו", "מאי", "קא", "מהני", "ליה"] ∧
     (words.drop 36).take 5 = ["לא", "ישאילנו", "ולא", "ישאל", "ממנו"]) ∧
    (restrictReverse m true ≠ restrictReverse m false ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AccessToTheSeventhYearField
