import VerifiedTalmud.Catalog
/-! 52a:7. Number the namers in the order of the homily, with the Holy One first. Only human namers in this paragraph are recorded. The paragraph gives the first three of the seven names. The homily is attributed to Rav Avira or to Rabbi Yehoshua ben Levi. -/
namespace Talmud.SevenNamesOfInclination
open Catalog

def words : List String := ["דרש", "ר'", "עוירא", "ואיתימא", "ר'", "יהושע", "בן", "לוי", "שבעה", "שמות", "יש", "לו", "ליצה\"ר", "הקב\"ה", "קראו", "רע", "שנאמר", "(בראשית", "ח,", "כא)", "כי", "יצר", "לב", "האדם", "רע", "מנעוריו", "משה", "קראו", "ערל", "שנאמר", "(דברים", "י,", "טז)", "ומלתם", "את", "ערלת", "לבבכם", "דוד", "קראו", "טמא", "שנאמר", "(תהלים", "נא,", "יב)", "לב", "טהור", "ברא", "לי", "אלהים", "מכלל", "דאיכא", "טמא"]

abbrev namer (p : Person) : Option Nat := if p = «moses» then some 2 else if p = «king-david» then some 3 else none

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 2).take 1 = ["עוירא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «moses» then decide ((words.drop 26).take 1 = ["משה"]) else
  if p = «king-david» then decide ((words.drop 37).take 1 = ["דוד"]) else
  false

theorem textualCase  :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 26).take 3 = ["משה", "קראו", "ערל"] ∧
     (words.drop 37).take 3 = ["דוד", "קראו", "טמא"]) ∧
    (namer «moses» = some 2 ∧ namer «king-david» = some 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (total shown : Nat) :
    (inPassage «rav-avira» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 8).take 4 = ["שבעה", "שמות", "יש", "לו"]) ∧
    (total = 7 → shown = 3 → total - shown = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenNamesOfInclination
