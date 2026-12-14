import VerifiedTalmud.Catalog
/-! 2a:4–6. The flags say one saw a sota and saw her in her disgrace. Whoever sees her so should vow to abstain from wine. Codes: 1 Ketubot, 2 Nedarim, 3 Nazir, 4 Sota. After Ketubot, which mentions vows, came Nedarim, then Nazir, which resembles vows, and only then Sota, placed beside Nazir as Rabbi taught. -/
namespace Talmud.NazirBesideSotahAndTractateOrder
open Catalog

def paragraph4 : List String := ["גמ׳", "מכדי", "תנא", "מנזיר", "סליק", "מאי", "תנא", "דקא", "תנא", "סוטה"]
def paragraph5 : List String := ["כדרבי", "דתניא", "רבי", "אומר", "למה", "נסמכה", "פרשת", "נזיר", "לפרשת", "סוטה", "לומר", "לך", "שכל", "הרואה", "סוטה", "בקלקולה", "יזיר", "עצמו", "מן", "היין"]
def paragraph6 : List String := ["וליתני", "סוטה", "והדר", "ליתני", "נזיר", "איידי", "דתנא", "כתובות", "ותנא", "המדיר", "תנא", "נדרים", "ואיידי", "דתנא", "נדרים", "תנא", "נזיר", "דדמי", "לנדרים", "וקתני", "סוטה", "כדרבי"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev shouldVow (sawSota inHerDisgrace : Bool) : Bool := sawSota && inHerDisgrace
abbrev position (tractate : Nat) : Nat := if tractate = 1 then 1 else if tractate = 2 then 2 else if tractate = 3 then 3 else if tractate = 4 then 4 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 12).take 3 = ["רבי", "אומר", "למה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 10 = ["לומר", "לך", "שכל", "הרואה", "סוטה", "בקלקולה", "יזיר", "עצמו", "מן", "היין"]) ∧
    (shouldVow true true = true ∧ shouldVow s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 40).take 7 = ["תנא", "נדרים", "ואיידי", "דתנא", "נדרים", "תנא", "נזיר"]) ∧
    (position 1 < position 2 ∧ position 2 < position 3 ∧ position 3 < position 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NazirBesideSotahAndTractateOrder
