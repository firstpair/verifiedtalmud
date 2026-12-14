import VerifiedTalmud.Catalog
/-! 65a:1–3. The first flag marks an animal set aside as a spare, the second the rule that the commandment is performed with the first. A mere spare is left to graze; one replacing a lost animal dies. Rava says that Rav follows Rabbi Yosei: the commandment is with the first, so the second was from the outset like one set aside in place of a lost animal. -/
namespace Talmud.SpareSinOfferingAndTheFirst
open Catalog

def paragraph1 : List String := ["הכל", "מודים", "שאם", "נתכפר", "בשאינה", "אבודה", "אבודה", "מתה"]
def paragraph2 : List String := ["אלא", "לרב", "הוה", "ליה", "כמפריש", "שתי", "חטאות", "לאחריות", "וא\"ר", "אושעי'", "הפריש", "שתי", "חטאות", "לאחריות", "מתכפר", "באחת", "מהם", "והשניה", "תרעה"]
def paragraph3 : List String := ["כיון", "דאמר", "רבא", "רב", "סבר", "לה", "כרבי", "יוסי", "דאמר", "מצוה", "בראשון", "מעיקרא", "כמפריש", "לאיבוד", "דמי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev secondDies (spare firstPreferred : Bool) := !spare || firstPreferred

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 28).take 4 = ["דאמר", "רבא", "רב", "סבר"]) else
  if p = «rav» then decide ((words.drop 30).take 5 = ["רב", "סבר", "לה", "כרבי", "יוסי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 33).take 5 = ["כרבי", "יוסי", "דאמר", "מצוה", "בראשון"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 9 = ["הפריש", "שתי", "חטאות", "לאחריות", "מתכפר", "באחת", "מהם", "והשניה", "תרעה"]) ∧
    (secondDies true false = false ∧ secondDies false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 36).take 6 = ["מצוה", "בראשון", "מעיקרא", "כמפריש", "לאיבוד", "דמי"]) ∧
    (secondDies s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SpareSinOfferingAndTheFirst
