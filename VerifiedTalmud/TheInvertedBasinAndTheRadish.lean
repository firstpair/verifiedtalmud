import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 77a:16–18. In the challenge to Rav Yeḥiel’s reduction of the wall height, compare a partially exposed fig or cake. Without the buried rim, loose covering does not by itself prevent removal. The comparison continues on 77b:1. The reply in the following line requires actual digging with tools. The model tests a visible item whose rim is caught in the soil. -/
namespace Talmud.TheInvertedBasinAndTheRadish
open Catalog

def paragraph16 : List String := ["וכי", "חבריה", "בארעא", "מאי", "הוי", "והא", "תניא", "פגה", "שהטמינה", "בתבן", "וחררה", "שהטמינה", "בגחלים", "אם", "מגולה", "מקצתה", "נטלת", "בשבת"]
def paragraph17 : List String := ["הכא", "במאי", "עסקינן", "דאית", "ליה", "אוגניים"]
def paragraph18 : List String := ["וכי", "אית", "ליה", "אוגניים", "מאי", "הוי", "והתנן", "הטומן", "לפת", "וצנון", "תחת", "הגפן", "בזמן"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
def context77ap14 : List String := ["אמר", "רב", "יחיאל", "כפה", "ספל", "ממעט"]
def context77bp1 : List String := ["שמקצת", "עלין", "מגולין", "אינו", "חושש", "לא", "משום", "כלאים", "ולא", "משום", "מעשר", "ולא", "משום", "שביעית", "וניטלין", "בשבת"]
def context77bp2 : List String := ["לא", "צריכא", "דבעי", "מרא", "וחצינא:"]
def liftable (exposed buriedRim needsDigging : Bool) :=
  exposed && !(buriedRim && needsDigging)
def inPassage (p : Person) : Bool :=
  if p = «rav-yehiel» then decide ((context77ap14.drop 1).take 2 = ["רב", "יחיאל"]) else
  false

theorem textualCase (visible : Bool) :
    (inPassage «rav-yehiel» = true ∧
     (words.drop 0).take 5 = ["וכי", "חבריה", "בארעא", "מאי", "הוי"] ∧
     (words.drop 7).take 11 = ["פגה", "שהטמינה", "בתבן", "וחררה", "שהטמינה", "בגחלים", "אם", "מגולה", "מקצתה", "נטלת", "בשבת"] ∧
     (words.drop 21).take 3 = ["דאית", "ליה", "אוגניים"]) ∧
    (((context77ap14.drop 3).take 3 = ["כפה", "ספל", "ממעט"] ∧ (context77bp1.drop 0).take 3 = ["שמקצת", "עלין", "מגולין"] ∧ (context77bp1.drop 14).take 2 = ["וניטלין", "בשבת"] ∧ (context77bp2.drop 2).take 3 = ["דבעי", "מרא", "וחצינא:"]) ∧ (liftable visible false false = true ↔ visible = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases visible <;> decide

theorem consequence (dig : Bool) :
    (inPassage «rav-yehiel» = true ∧
     (words.drop 24).take 6 = ["וכי", "אית", "ליה", "אוגניים", "מאי", "הוי"] ∧
     (words.drop 31).take 6 = ["הטומן", "לפת", "וצנון", "תחת", "הגפן", "בזמן"]) ∧
    (((context77ap14.drop 3).take 3 = ["כפה", "ספל", "ממעט"] ∧ (context77bp1.drop 0).take 3 = ["שמקצת", "עלין", "מגולין"] ∧ (context77bp1.drop 14).take 2 = ["וניטלין", "בשבת"] ∧ (context77bp2.drop 2).take 3 = ["דבעי", "מרא", "וחצינא:"]) ∧ (liftable true true dig ≠ liftable true false false ↔ dig = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases dig <;> decide

end Talmud.TheInvertedBasinAndTheRadish
