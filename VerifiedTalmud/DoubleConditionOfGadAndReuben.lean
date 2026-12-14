import VerifiedTalmud.Catalog
/-! 61a:11. If the double condition were not needed, why write “but if they will not pass over … they shall have possessions among you in Canaan”? The flags are Rabbi Meir’s view and that the condition was stated both ways. That the second half of the verse was needed for its own content, so a condition binds without being doubled. -/
namespace Talmud.DoubleConditionOfGadAndReuben
open Catalog

def words : List String := ["גמ׳", "שפיר", "קאמר", "ליה", "ר'", "חנינא", "בן", "גמליאל", "לר\"מ", "אמר", "לך", "רבי", "מאיר", "אי", "סלקא", "דעתך", "לאו", "לתנאי", "כפול", "הוא", "דאתא", "לכתוב", "ואם", "לא", "יעברו", "ונאחזו", "בתוככם", "בארץ", "כנען"]

abbrev conditionBinds (meir doubled : Bool) : Bool := !meir || doubled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 4).take 4 = ["ר'", "חנינא", "בן", "גמליאל"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 4 = ["אמר", "לך", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 9).take 12 = ["אמר", "לך", "רבי", "מאיר", "אי", "סלקא", "דעתך", "לאו", "לתנאי", "כפול", "הוא", "דאתא"]) ∧
    (conditionBinds true false = false ∧ conditionBinds true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 7 = ["שפיר", "קאמר", "ליה", "ר'", "חנינא", "בן", "גמליאל"]) ∧
    (conditionBinds false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubleConditionOfGadAndReuben
