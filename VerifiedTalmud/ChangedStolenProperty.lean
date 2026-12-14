import VerifiedTalmud.Catalog
/-! 94b:2–4. The first flag marks a changed object and the second Torah law. By Torah law it is returned as is; by rabbinic law the robber pays its value. The first flag marks a change and the second that it can revert, like planed boards made into vessels. A change that reverts does not acquire. Rabbi Yaakov is left unnamed. -/
namespace Talmud.ChangedStolenProperty
open Catalog

def paragraph2 : List String := ["א\"ר", "חייא", "בר", "אבא", "אמר", "רבי", "יוחנן", "דבר", "תורה", "גזילה", "הנשתנית", "חוזרת", "בעיניה", "שנאמר", "(ויקרא", "ה,", "כג)", "והשיב", "את", "הגזלה", "אשר", "גזל", "מכל", "מקום", "ואם", "תאמר", "משנתנו", "משום", "תקנת", "השבים"]
def paragraph3 : List String := ["ומי", "אמר", "ר'", "יוחנן", "הכי", "והאמר", "רבי", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "לא", "הספיק", "ליתנו", "לו", "עד", "שצבעו", "פטור"]
def paragraph4 : List String := ["אמר", "להו", "ההוא", "מדרבנן", "ורבי", "יעקב", "שמיה", "לדידי", "מפרשא", "לי", "מיניה", "דרבי", "יוחנן", "כגון", "שגזל", "עצים", "משופין", "ועשאן", "כלים", "דהוה", "ליה", "שינוי", "החוזר", "לברייתו:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev returnsItself (changed torahLevel : Bool) := !changed || torahLevel
abbrev acquiresByChange (changed reversible : Bool) := changed && !reversible

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 1).take 4 = ["חייא", "בר", "אבא", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 4 = ["רבי", "יוחנן", "דבר", "תורה"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["גזילה", "הנשתנית", "חוזרת", "בעיניה"]) ∧
    (returnsItself true true = true ∧ returnsItself true false = false ∧ returnsItself false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 70).take 2 = ["שינוי", "החוזר"]) ∧
    (acquiresByChange true true = false ∧ acquiresByChange c false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChangedStolenProperty
