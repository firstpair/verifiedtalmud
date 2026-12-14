import VerifiedTalmud.Catalog
/-! 4a:4–5. A true flag marks a time of war and a false flag a time of judgment. The flag marks Israel. The paragraph also records a different reading by Rav Ḥinena bar Pappa. -/
namespace Talmud.PowerAndWrathContrasts
open Catalog

def paragraph4 : List String := ["רב", "חיננא", "בר", "פפא", "רמי", "כתיב", "(איוב", "לז,", "כג)", "שדי", "לא", "מצאנוהו", "שגיא", "כח", "וכתיב", "(תהלים", "קמז,", "ה)", "גדול", "אדונינו", "ורב", "כח", "וכתיב", "(שמות", "טו,", "ו)", "ימינך", "ה'", "נאדרי", "בכח", "לא", "קשיא", "כאן", "בשעת", "הדין", "כאן", "בשעת", "מלחמה"]
def paragraph5 : List String := ["רבי", "חמא", "בר'", "חנינא", "רמי", "כתיב", "(ישעיהו", "כז,", "ד)", "חימה", "אין", "לי", "וכתיב", "(נחום", "א,", "ב)", "נוקם", "ה'", "ובעל", "חימה", "לא", "קשיא", "כאן", "בישראל", "כאן", "בעובדי", "כוכבים", "רב", "חיננא", "בר", "פפא", "אמר", "חימה", "אין", "לי", "שכבר", "נשבעתי", "מי", "יתנני", "שלא", "נשבעתי", "אהיה", "שמיר", "ושית", "וגו'"]

def words : List String := paragraph4 ++ paragraph5
abbrev showsPower (war : Bool) := war
abbrev wrath (israel : Bool) := !israel

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hananiah-b-pappus» then decide ((words.drop 1).take 3 = ["חיננא", "בר", "פפא"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 39).take 3 = ["חמא", "בר'", "חנינא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 32).take 6 = ["כאן", "בשעת", "הדין", "כאן", "בשעת", "מלחמה"]) ∧
    (showsPower a ≠ showsPower b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (i : Bool) :
    (inPassage «rebbi-hananiah-b-pappus» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 60).take 5 = ["כאן", "בישראל", "כאן", "בעובדי", "כוכבים"]) ∧
    (wrath i = false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PowerAndWrathContrasts
