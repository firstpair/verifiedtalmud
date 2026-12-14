import VerifiedTalmud.Catalog
/-! 5b:15–17. The flags record validity of the offering and atonement for its owner. The obligation follows the one who gave birth. Compare her with an heir. -/
namespace Talmud.ValidWithoutAtonement
open Catalog

def paragraph15 : List String := ["יתבי", "רב", "נחמן", "ורב", "ששת", "ויתיב", "רב", "אדא", "בר", "מתנה", "גבייהו", "ויתבי", "וקאמרי", "הא", "דקאמר", "רבי", "אלעזר", "מצינו", "בבאין", "לאחר", "מיתה", "שהן", "כשרין", "ואין", "מרצין", "לימא", "ליה", "ריש", "לקיש", "הנהו", "נמי", "לייתו", "ולירצו"]
def paragraph16 : List String := ["אמר", "להן", "רב", "אדא", "בר", "מתנה", "יולדת", "אם", "היא", "ילדה", "בניה", "מי", "ילדו"]
def paragraph17 : List String := ["מתקיף", "לה", "רב", "אסי", "ומאן", "לימא", "לן", "דאי", "איכא", "כמה", "עשה", "גבה", "לא", "מיתכפרא", "וכיון", "דכי", "איכא", "כמה", "עשה", "גבה", "מיכפרא", "יורשיה", "נמי", "מיכפר"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev status (valid atones : Bool) := valid && !atones
abbrev obliged (gaveBirth : Bool) := gaveBirth

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 4).take 1 = ["ששת"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 7).take 3 = ["אדא", "בר", "מתנה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 16).take 1 = ["אלעזר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 1 = ["לקיש"]) else
  if p = «rav-assi» then decide ((words.drop 49).take 1 = ["אסי"]) else
  false

theorem textualCase (v a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 17).take 8 = ["מצינו", "בבאין", "לאחר", "מיתה", "שהן", "כשרין", "ואין", "מרצין"]) ∧
    (status v a = true ↔ v = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-assi» = true ∧
     (words.drop 39).take 7 = ["יולדת", "אם", "היא", "ילדה", "בניה", "מי", "ילדו"]) ∧
    (obliged true ≠ obliged h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ValidWithoutAtonement
