import VerifiedTalmud.Catalog
/-! 68a:10–11. The flags mark having coins and having a money changer to assess them. He first learned it from Rabbi Eliezer without understanding it. The record marks the one who explained it. -/
namespace Talmud.CoinsWithoutAMoneyChanger
open Catalog

def paragraph10 : List String := ["למוצאי", "שבת", "פגע", "בו", "רבי", "עקיבא", "מן", "קיסרי", "ללוד", "היה", "מכה", "בבשרו", "עד", "שדמו", "שותת", "לארץ", "פתח", "עליו", "בשורה", "ואמר", "(מלכים", "ב", "ב,", "יב)", "אבי", "אבי", "רכב", "ישראל", "ופרשיו", "הרבה", "מעות", "יש", "לי", "ואין", "לי", "שולחני", "להרצותן"]
def paragraph11 : List String := ["אלמא", "מרבי", "אליעזר", "גמרה", "גמרה", "מרבי", "אליעזר", "ולא", "סברה", "הדר", "גמרה", "מרבי", "יהושע", "ואסברה", "ניהליה"]

def words : List String := paragraph10 ++ paragraph11
abbrev canExchange (coins changer : Bool) := coins && changer
abbrev explainedBy (p : Person) : Bool := decide (p = «rabbi-yehoshua-b-hananyah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 4 = ["פגע", "בו", "רבי", "עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 38).take 3 = ["מרבי", "אליעזר", "גמרה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 48).take 3 = ["מרבי", "יהושע", "ואסברה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 29).take 8 = ["הרבה", "מעות", "יש", "לי", "ואין", "לי", "שולחני", "להרצותן"]) ∧
    (canExchange true c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 46).take 6 = ["הדר", "גמרה", "מרבי", "יהושע", "ואסברה", "ניהליה"]) ∧
    (∀ p : Person, explainedBy p = true → p = «rabbi-yehoshua-b-hananyah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.CoinsWithoutAMoneyChanger
