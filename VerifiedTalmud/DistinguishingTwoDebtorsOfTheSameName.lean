import VerifiedTalmud.Catalog
/-! 172a:11–14. Treat the two Yosef ben Shimon names as examples. A field helps only if its values differ, including priestly status. Model explicit identification from the text alone. The force of possession of the note is left open. -/
namespace Talmud.DistinguishingTwoDebtorsOfTheSameName
open Catalog

def paragraph11 : List String := ["שנים", "שהיו", "בעיר", "אחת", "שם", "אחד", "יוסף", "בן", "שמעון", "ושם", "אחר", "יוסף", "בן", "שמעון", "אין", "יכולין", "להוציא", "שטר", "חוב", "זה", "על", "זה", "ולא", "אחר", "יכול", "להוציא", "עליהן", "שטר", "חוב"]
def paragraph12 : List String := ["נמצא", "לאחד", "בין", "שטרותיו", "שטרו", "של", "יוסף", "בן", "שמעון", "פרוע", "שטרות", "שניהן", "פרועין"]
def paragraph13 : List String := ["כיצד", "יעשו", "ישלשו", "ואם", "היו", "משולשין", "יכתבו", "סימן", "ואם", "היו", "מסומנין", "יכתבו", "כהן:"]
def paragraph14 : List String := ["גמ׳", "ההוא", "שטרא", "דנפק", "לבי", "דינא", "דרב", "הונא", "דהוה", "כתיב", "ביה", "אני", "פלוני", "בר", "פלוני", "לויתי", "מנה", "ממך"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev distinctDebtor (ancestry mark priest : Bool) := ancestry || mark || priest
abbrev unambiguous (debtor lender : Bool) := debtor && lender

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 61).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (a m p : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 10 = ["שם", "אחד", "יוסף", "בן", "שמעון", "ושם", "אחר", "יוסף", "בן", "שמעון"] ∧
     (words.drop 39).take 3 = ["שטרות", "שניהן", "פרועין"] ∧
     (words.drop 42).take 13 = ["כיצד", "יעשו", "ישלשו", "ואם", "היו", "משולשין", "יכתבו", "סימן", "ואם", "היו", "מסומנין", "יכתבו", "כהן:"]) ∧
    (distinctDebtor a m p = false ↔ a = false ∧ m = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases m <;> cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 56).take 7 = ["ההוא", "שטרא", "דנפק", "לבי", "דינא", "דרב", "הונא"] ∧
     (words.drop 66).take 7 = ["אני", "פלוני", "בר", "פלוני", "לויתי", "מנה", "ממך"]) ∧
    (unambiguous d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DistinguishingTwoDebtorsOfTheSameName
