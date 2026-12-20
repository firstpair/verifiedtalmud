import VerifiedTalmud.Catalog
/-! 25a:9. The coordinates represent authority to eat ḥalla and recognition for lineage. Give both signs the same narrower target. Even an effective sign then establishes the first without the second. Use the legal levels reported by Rav Huna son of Rav Yehoshua from the study hall, before his further response. The step from a rabbinic practice to biblical ḥalla does not require extending recognition to lineage. -/
namespace Talmud.TwoTargetsForPriestlyEvidence
open Catalog

def words : List String := ["קתני", "מיהת", "נשיאות", "כפים", "מאי", "לאו", "ליוחסין", "לא", "לחלה", "הא", "דומיא", "דחילוק", "גרנות", "קתני", "מה", "חילוק", "גרנות", "ליוחסין", "אף", "נשיאות", "כפים", "ליוחסין", "לא", "חילוק", "גרנות", "גופה", "לחלה", "קסבר", "תרומה", "בזמן", "הזה", "דרבנן", "וחלה", "דאורייתא", "ומסקינן", "מתרומה", "דרבנן", "לחלה", "דאורייתא"]
def context25ap10 : List String := ["וכדאשכחינהו", "רב", "הונא", "בריה", "דרב", "יהושע", "לרבנן", "דאמר", "רב", "הונא", "בריה", "דרב", "יהושע", "אשכחתינהו", "לרבנן", "בבי", "רב", "דיתבי", "וקאמרי", "אפילו", "למאן", "דאמר", "תרומה", "בזמן", "הזה", "דרבנן", "חלה", "דאורייתא", "שהרי", "ז'", "שכיבשו", "וז'", "שחילקו", "נתחייבו", "בחלה", "ולא", "נתחייבו", "בתרומה"]
def context25ap7 : List String := ["ת\"ש", "חזקה", "לכהונה", "נשיאות", "כפים", "וחילוק", "גרנות", "בא\"י", "ובסוריא", "ובכל", "מקום", "ששלוחי", "ראש", "חודש", "מגיעין", "נשיאות", "כפים", "ראיה", "אבל", "לא", "חילוק", "גרנות"]


def authorization (evidence lineage : Bool) := (evidence, evidence && lineage)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((context25ap10.drop 1).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem narrowTarget (e : Bool) :
    ((context25ap7.drop 1).take 6 = ["חזקה", "לכהונה", "נשיאות", "כפים", "וחילוק", "גרנות"] ∧
     (words.drop 4).take 5 = ["מאי", "לאו", "ליוחסין", "לא", "לחלה"] ∧
     (words.drop 22).take 5 = ["לא", "חילוק", "גרנות", "גופה", "לחלה"]) ∧
    ((authorization e false).2 = false ∧ (authorization e false ≠ authorization e true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem levels (l : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context25ap10.drop 22).take 6 = ["תרומה", "בזמן", "הזה", "דרבנן", "חלה", "דאורייתא"] ∧
     (words.drop 27).take 7 = ["קסבר", "תרומה", "בזמן", "הזה", "דרבנן", "וחלה", "דאורייתא"] ∧
     (words.drop 34).take 5 = ["ומסקינן", "מתרומה", "דרבנן", "לחלה", "דאורייתא"]) ∧
    ((authorization true l).1 = true ∧ ((authorization true l).2 = false ↔ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TwoTargetsForPriestlyEvidence
