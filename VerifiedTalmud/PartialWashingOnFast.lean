import VerifiedTalmud.Catalog
/-! 77b:4–6. The flag records being soiled with mud or excrement. Partial and full washing are treated alike, so only this flag matters. He would not feed even with one washed hand. The decree required two. Abaye gives the reason for the washing. -/
namespace Talmud.PartialWashingOnFast
open Catalog

def paragraph4 : List String := ["ת\"ר", "אסור", "לרחוץ", "מקצת", "גופו", "ככל", "גופו", "ואם", "היה", "מלוכלך", "בטיט", "ובצואה", "רוחץ", "כדרכו", "ואינו", "חושש", "אסור", "לסוך", "מקצת", "גופו", "ככל", "גופו", "ואם", "היה", "חולה", "או", "שהיו", "לו", "חטטין", "בראשו", "סך", "כדרכו", "ואינו", "חושש"]
def paragraph5 : List String := ["תנא", "דבי", "מנשה", "רשב\"ג", "אומר", "מדיחה", "אשה", "ידה", "אחת", "במים", "ונותנת", "פת", "לתינוק", "ואינה", "חוששת"]
def paragraph6 : List String := ["אמרו", "עליו", "על", "שמאי", "הזקן", "שלא", "רצה", "להאכיל", "בידו", "אחת", "וגזרו", "עליו", "להאכיל", "בשתי", "ידים", "מ\"ט", "אמר", "אביי", "משום", "שיבתא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev mayWash (dirty : Bool) := dirty

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 52).take 1 = ["שמאי"]) else
  if p = «abaye» then decide ((words.drop 66).take 1 = ["אביי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shammai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 1).take 6 = ["אסור", "לרחוץ", "מקצת", "גופו", "ככל", "גופו"] ∧
     (words.drop 7).take 9 = ["ואם", "היה", "מלוכלך", "בטיט", "ובצואה", "רוחץ", "כדרכו", "ואינו", "חושש"]) ∧
    (mayWash d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (w d : Nat) :
    (inPassage «shammai» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 54).take 5 = ["שלא", "רצה", "להאכיל", "בידו", "אחת"] ∧
     (words.drop 59).take 5 = ["וגזרו", "עליו", "להאכיל", "בשתי", "ידים"]) ∧
    (w = 0 → d = 2 → w < 1 ∧ 1 < d) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PartialWashingOnFast
