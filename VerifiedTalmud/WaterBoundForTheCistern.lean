import VerifiedTalmud.Catalog
/-! 79b:3–4. Assume the thing is bound to come, like dates of a palm. The objection limits his view to things bound to come. Rava finds such a case in water and doves that reach the cistern and dovecote through his own courtyard and cote. -/
namespace Talmud.WaterBoundForTheCistern
open Catalog

def paragraph3 : List String := ["דתנא", "קמא", "סבר", "לה", "כרבנן", "דאמרי", "אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם", "ור\"א", "ברבי", "שמעון", "סבר", "כר\"מ", "דאמר", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]
def paragraph4 : List String := ["אימור", "דשמעת", "ליה", "לרבי", "מאיר", "כגון", "פירות", "דקל", "דעבידי", "דאתו", "הני", "מי", "יימר", "דאתו", "אמר", "רבא", "משכחת", "לה", "במים", "הבאין", "דרך", "חצרו", "לבור", "ויונים", "הבאין", "דרך", "שובכו", "לשובך"]

def words : List String := paragraph3 ++ paragraph4
abbrev transfers (existsYet meirView boundToCome : Bool) := existsYet || (meirView && boundToCome)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 28).take 2 = ["לרבי", "מאיר"]) else
  if p = «rava» then decide ((words.drop 39).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 7 = ["אין", "אדם", "מקנה", "דבר", "שלא", "בא", "לעולם"]) ∧
    (transfers false m true = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rava» = true ∧
     (words.drop 35).take 4 = ["הני", "מי", "יימר", "דאתו"]) ∧
    (transfers false true b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WaterBoundForTheCistern
