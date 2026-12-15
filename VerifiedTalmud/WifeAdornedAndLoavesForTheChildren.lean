import VerifiedTalmud.Catalog
/-! 23b:5–6. The flags mark that her husband is returning and that this keeps his eyes from other women. She adorned herself so that he would not set his eyes on another woman. One to the older child, who stays at home, and two to the younger, who sits in the study house: three in all. -/
namespace Talmud.WifeAdornedAndLoavesForTheChildren
open Catalog

def paragraph5 : List String := ["מאי", "טעמא", "כי", "מטא", "מר", "למתא", "נפקא", "דביתהו", "דמר", "כי", "מיקשטא", "אמר", "להו", "כדי", "שלא", "אתן", "עיני", "באשה", "אחרת", "מאי", "טעמא", "עיילא", "היא", "ברישא", "והדר", "עייל", "מר", "אבתרה", "והדר", "עיילינן", "אנן", "אמר", "להו", "משום", "דלא", "בדקיתו", "לי"]
def paragraph6 : List String := ["מאי", "טעמא", "כי", "כריך", "מר", "ריפתא", "לא", "אמר", "לן", "איתו", "כרוכו", "משום", "דלא", "נפישא", "ריפתא", "ואמינא", "לא", "אחזיק", "בהו", "ברבנן", "טיבותא", "בחנם", "מאי", "טעמא", "יהיב", "מר", "לינוקא", "קשישא", "חדא", "ריפתא", "ולזוטרא", "תרי", "אמר", "להו", "האי", "קאי", "בביתא", "והאי", "יתיב", "בבי", "כנישתא"]

def words : List String := paragraph5 ++ paragraph6
abbrev adornedFor (husbandReturns avoidsOthers : Bool) : Bool := husbandReturns && avoidsOthers
abbrev loaves (elder younger : Nat) : Nat := elder + younger

theorem textualCase (h a : Bool) :
    ((words.drop 13).take 6 = ["כדי", "שלא", "אתן", "עיני", "באשה", "אחרת"]) ∧
    (adornedFor h a = true ↔ h = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (e y : Nat) :
    ((words.drop 61).take 8 = ["יהיב", "מר", "לינוקא", "קשישא", "חדא", "ריפתא", "ולזוטרא", "תרי"]) ∧
    (e = 1 → y = 2 → loaves e y = 3) := by
  refine ⟨by decide, ?_⟩
  unfold loaves
  omega

end Talmud.WifeAdornedAndLoavesForTheChildren
