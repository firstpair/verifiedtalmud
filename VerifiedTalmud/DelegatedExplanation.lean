import VerifiedTalmud.Catalog
/-! 87a:10–11. Record who was asked: Rav Huna bar Ḥinnana asked Rava, and Rava told Rav Pappa to explain. Let p be Purim and e the end of Adar, counted as days of the month. The earlier view stopped at Purim. -/
namespace Talmud.DelegatedExplanation
open Catalog

def paragraph10 : List String := ["א\"ל", "רב", "הונא", "בר", "חיננא", "לרבא", "תרגמא", "לי", "להא", "מתניתא", "אליבא", "דר\"מ", "א\"ל", "רבא", "לרב", "פפא", "פוק", "תרגמא", "ליה"]
def paragraph11 : List String := ["כי", "יפלא", "במופלא", "שבב\"ד", "הכתוב", "מדבר", "ממך", "זה", "יועץ", "שיודע", "לעבר", "שנים", "ולקבוע", "חדשים", "כדתנן", "הן", "העידו", "שמעברים", "את", "השנה", "כל", "אדר", "שהיו", "אומרים", "עד", "הפורים"]

def words : List String := paragraph10 ++ paragraph11
abbrev explainer (p : Person) : Option Person := if p = «rav-huna-b-chinana» then some «rava» else if p = «rava» then some «rav-pappa» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-chinana» then decide ((words.drop 2).take 3 = ["הונא", "בר", "חיננא"]) else
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  if p = «rav-pappa» then decide ((words.drop 15).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 16).take 3 = ["פוק", "תרגמא", "ליה"]) ∧
    (explainer «rav-huna-b-chinana» = some «rava» ∧ explainer «rava» = some «rav-pappa») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p e d : Nat) :
    (inPassage «rav-huna-b-chinana» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 39).take 6 = ["כל", "אדר", "שהיו", "אומרים", "עד", "הפורים"]) ∧
    (p < e → d ≤ p → d < e) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DelegatedExplanation
