import VerifiedTalmud.Catalog
/-! 135b:8. Rava presents cases for Rav Ḥama. Among the two purchase examples the eighth day occurs only in the combined purchase followed by immersion before birth. These are historical classifications. Compare the separate purchasers with the home-born cases distinguished by immersion relative to birth in 135b:7. Exhibit all four combinations in this passage. -/
namespace Talmud.TwoPurchasesInTheEightDayDiscussion
open Catalog

def words : List String := ["מקנת", "כסף", "נימול", "לשמנה", "כגון", "שלקח", "שפחה", "מעוברת", "והטבילה", "ואח\"כ", "ילדה", "מקנת", "כסף", "נימול", "לאחד", "כגון", "שלקח", "זה", "שפחה", "וזה", "עוברה"]

def context135bp7 : List String := ["(אמר", "רבא)", "בשלמא", "לר'", "חמא", "משכחת", "לה", "יליד", "בית", "נימול", "לא'", "יליד", "בית", "נימול", "לח'", "מקנת", "כסף", "נימול", "לא'", "ומקנת", "כסף", "נימול", "לח'", "ילדה", "ואח\"כ", "הטבילה", "זהו", "יליד", "בית", "שנימול", "לאחד", "הטבילה", "ואח\"כ", "ילדה", "זהו", "יליד", "בית", "שנימול", "לח'"]
def context135bp5 : List String := ["ויש", "יליד", "בית", "שנימול", "לשמנה", "כיצד", "לקח", "שפחה", "ונתעברה", "אצלו", "וילדה", "זהו", "יליד", "בית", "הנימול", "לשמנה", "רב", "חמא", "אומר", "ילדה", "ואח\"כ", "הטבילה", "זהו", "יליד", "בית", "שנימול", "לאחד", "הטבילה", "ואחר", "כך", "ילדה", "זהו", "יליד", "בית", "הנימול", "לשמנה"]
inductive Example where
  | beforeBirth | afterBirth | together | separately
  deriving DecidableEq
def purchased (e : Example) := e == .together || e == .separately
def day (e : Example) : Nat := if e == .beforeBirth || e == .together then 8 else 1
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context135bp7.drop 0).take 2 = ["(אמר", "רבא)"]) else
  if p = «rav-hama» then decide ((context135bp5.drop 16).take 2 = ["רב", "חמא"]) else
  false

theorem textualCase (e : Example) :
    (inPassage «rava» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 0).take 11 = ["מקנת", "כסף", "נימול", "לשמנה", "כגון", "שלקח", "שפחה", "מעוברת", "והטבילה", "ואח\"כ", "ילדה"]) ∧
    (purchased e = true → (day e = 8 ↔ e = .together)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-hama» = true ∧
     (words.drop 11).take 10 = ["מקנת", "כסף", "נימול", "לאחד", "כגון", "שלקח", "זה", "שפחה", "וזה", "עוברה"]) ∧
    (((context135bp7.drop 23).take 8 = ["ילדה", "ואח\"כ", "הטבילה", "זהו", "יליד", "בית", "שנימול", "לאחד"]) ∧ (∀ bought eight : Bool, ∃ e, purchased e = bought ∧ day e = (if eight then 8 else 1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro bought eight
  cases bought <;> cases eight
  · exact ⟨.afterBirth, by decide⟩
  · exact ⟨.beforeBirth, by decide⟩
  · exact ⟨.separately, by decide⟩
  · exact ⟨.together, by decide⟩

end Talmud.TwoPurchasesInTheEightDayDiscussion
