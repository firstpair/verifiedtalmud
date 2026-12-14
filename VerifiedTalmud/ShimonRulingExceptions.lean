import VerifiedTalmud.Catalog
/-! 157a:3–4. Code the two tannaitic positions as true and false. The assignment swaps the houses, so they still differ. The first view excepts what is set aside as repulsive. The second excepts only what is set aside because of a prohibition. Rav Aḥa and Ravina are not modeled because the paragraph does not say who held which view. -/
namespace Talmud.ShimonRulingExceptions
open Catalog

def paragraph3 : List String := ["ר'", "יוחנן", "סתמא", "אחרינא", "אשכח", "ב\"ש", "אומרים", "מגביהין", "מעל", "השלחן", "עצמות", "וקליפין", "וב\"ה", "אומרים", "מסלק", "את", "הטבלה", "כולה", "ומנערה", "וא\"ר", "נחמן", "אנו", "אין", "לנו", "אלא", "ב\"ש", "כרבי", "יהודה", "וב\"ה", "כר\"ש"]
def paragraph4 : List String := ["פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "בכל", "השבת", "כולה", "הלכה", "כר\"ש", "לבר", "ממוקצה", "מחמת", "מיאוס", "ומאי", "ניהו", "נר", "ישן", "וחד", "אמר", "במוקצה", "מחמת", "מיאוס", "נמי", "הלכה", "כר\"ש", "לבר", "ממוקצה", "מחמת", "איסור", "ומאי", "ניהו", "נר", "שהדליקו", "בה", "באותה", "שבת", "אבל", "מוקצה", "מחמת", "חסרון", "כיס", "אפילו", "ר\"ש", "מודה", "דתנן", "כל", "הכלים", "ניטלין", "בשבת", "חוץ", "ממסר", "הגדול", "ויתד", "של", "מחרישה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev viewA (repulsive : Bool) := !repulsive
abbrev viewB (repulsive prohibited : Bool) := repulsive || !prohibited

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 20).take 1 = ["נחמן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 2 = ["כרבי", "יהודה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 4 = ["אנו", "אין", "לנו", "אלא"] ∧
     (words.drop 26).take 2 = ["כרבי", "יהודה"]) ∧
    ((!a) ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 4 = ["לבר", "ממוקצה", "מחמת", "מיאוס"] ∧
     (words.drop 52).take 4 = ["במוקצה", "מחמת", "מיאוס", "נמי"] ∧
     (words.drop 58).take 4 = ["לבר", "ממוקצה", "מחמת", "איסור"]) ∧
    (viewA true ≠ viewB true false ∧ viewA false = viewB false false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShimonRulingExceptions
