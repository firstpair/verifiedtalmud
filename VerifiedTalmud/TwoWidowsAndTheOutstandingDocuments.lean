import VerifiedTalmud.Catalog
/-! 50b:1–3. In these two-action cases each levirate betrothal requires a bill to undo it. Ḥalitza is still needed in both. Fix a bill for the first widow. Another bill leaves only ḥalitza, while a betrothal of the second adds one outstanding bill. -/
namespace Talmud.TwoWidowsAndTheOutstandingDocuments
open Catalog

def paragraph1 : List String := ["אחת", "יבמה", "אחת", "ליבם", "אחד", "ואחת", "שתי", "יבמות", "ליבם", "אחד", "כיצד", "עשה", "מאמר", "בזו", "ומאמר", "בזו", "צריכות", "שני", "גיטין", "וחליצה", "מאמר", "בזו", "וגט", "לזו", "צריכה", "גט", "וחליצה", "מאמר", "בזו", "ובעל", "את", "זו", "צריכות", "ב'", "גיטין", "וחליצה", "מאמר", "בזו", "וחלץ", "לזו", "הראשונה", "צריכה", "גט"]
def paragraph2 : List String := ["גט", "לזו", "וגט", "לזו", "צריכות", "הימנו", "חליצה", "גט", "לזו", "ובעל", "את", "זו", "צריכה", "גט", "וחליצה", "גט", "לזו", "ומאמר", "בזו", "צריכה", "גט", "וחליצה", "גט", "לזו", "וחלץ", "לזו", "אין", "אחר", "חליצה", "כלום"]
def paragraph3 : List String := ["חלץ", "וחלץ", "או", "חלץ", "ועשה", "מאמר", "נתן", "גט", "ובעל", "או", "בעל", "ובעל", "או", "בעל", "ועשה", "מאמר", "נתן", "גט", "וחלץ", "אין", "אחר", "חליצה", "כלום", "בין", "יבם", "אחד", "לשתי", "יבמות", "בין", "שני", "יבמין", "ליבמה", "אחת"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev bills322 (first second : Bool) := first.toNat + second.toNat

theorem textualCase  :
    ((words.drop 11).take 9 = ["עשה", "מאמר", "בזו", "ומאמר", "בזו", "צריכות", "שני", "גיטין", "וחליצה"] ∧
     (words.drop 20).take 7 = ["מאמר", "בזו", "וגט", "לזו", "צריכה", "גט", "וחליצה"]) ∧
    (bills322 true true = 2 ∧ bills322 true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    ((words.drop 43).take 7 = ["גט", "לזו", "וגט", "לזו", "צריכות", "הימנו", "חליצה"] ∧
     (words.drop 58).take 7 = ["גט", "לזו", "ומאמר", "בזו", "צריכה", "גט", "וחליצה"]) ∧
    (bills322 false m = 1 ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoWidowsAndTheOutstandingDocuments
