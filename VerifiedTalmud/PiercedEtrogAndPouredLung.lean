import VerifiedTalmud.Catalog
/-! 36a:2–4. Sizes count in issar coins. A hole right through disqualifies at any size; one that does not go through disqualifies at the size of an issar. Ulla bar Ḥanina is not in the catalog, so only Ulla, who speaks later in the span, is linked. The flags mark a lung that has dissolved and intact bronchial tubes. Such a lung is fit only while the tubes remain. -/
namespace Talmud.PiercedEtrogAndPouredLung
open Catalog

def paragraph2 : List String := ["נסדק", "ניקב:", "תני", "עולא", "בר", "חנינא", "ניקב", "נקב", "מפולש", "במשהו", "ושאינו", "מפולש", "בכאיסר"]
def paragraph3 : List String := ["בעי", "רבא", "נולדו", "באתרוג", "סימני", "טרפה", "מהו", "מאי", "קמיבעיא", "ליה", "אי", "נקלף", "תנינא", "אי", "נסדק", "תנינא", "אי", "ניקב", "תנינא"]
def paragraph4 : List String := ["כי", "קא", "מיבעיא", "ליה", "כדעולא", "אמר", "רבי", "יוחנן", "ריאה", "שנשפכה", "כקיתון", "כשרה", "ואמר", "רבא", "והוא", "דקיימא", "סימפונהא", "הא", "לא", "קיימי", "סימפונהא", "טרפה", "הכא", "מאי", "דלמא", "התם", "הוא", "דלא", "שליט", "בה", "אוירא", "הדר", "בריא", "אבל", "הכא", "דשליט", "בה", "אוירא", "סרוחי", "מסרחת", "או", "דלמא", "לא", "שנא"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev unfitPierced (throughHole : Bool) (sizeInIssar : Nat) : Bool := (throughHole && decide (0 < sizeInIssar)) || decide (1 ≤ sizeInIssar)
abbrev lungFit (pouredOut bronchiIntact : Bool) := !pouredOut || bronchiIntact

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 36).take 1 = ["כדעולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 2 = ["רבי", "יוחנן"]) else
  if p = «rava» then decide ((words.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 7 = ["ניקב", "נקב", "מפולש", "במשהו", "ושאינו", "מפולש", "בכאיסר"]) ∧
    (unfitPierced t 1 = true ∧ unfitPierced true 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 46).take 3 = ["והוא", "דקיימא", "סימפונהא"]) ∧
    (lungFit true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PiercedEtrogAndPouredLung
