import VerifiedTalmud.Catalog
/-! 71a:16–17. Yehuda interprets the spatial expression as markets. Elazar interprets the temporal one through a change of fortune. Model only Elazar’s movement from bad to good. Continuing good fortune lacks that starting condition. -/
namespace Talmud.ThePlacesAndYearsOfLife
open Catalog

def paragraph16 : List String := ["(תהלים", "קטז,", "ט)", "אתהלך", "לפני", "ה'", "בארצות", "החיים", "אמר", "רב", "יהודה", "זה", "מקום", "שווקים"]
def paragraph17 : List String := ["(משלי", "ג,", "ב)", "כי", "אורך", "ימים", "ושנות", "חיים", "ושלום", "יוסיפו", "לך", "וכי", "יש", "שנים", "של", "חיים", "ויש", "שנים", "שאינן", "של", "חיים", "אמר", "רבי", "אלעזר", "אלו", "שנותיו", "של", "אדם", "המתהפכות", "עליו", "מרעה", "לטובה"]

def words : List String := paragraph16 ++ paragraph17
inductive Gloss where | markets | reversal deriving DecidableEq
abbrev sense (years : Bool) := if years then Gloss.reversal else Gloss.markets
abbrev improves (beforeGood afterGood : Bool) := !beforeGood && afterGood

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 2 = ["רב", "יהודה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 36).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 2 = ["בארצות", "החיים"] ∧
     (words.drop 11).take 3 = ["זה", "מקום", "שווקים"] ∧
     (words.drop 20).take 2 = ["ושנות", "חיים"] ∧
     (words.drop 44).take 2 = ["מרעה", "לטובה"]) ∧
    (sense false = .markets ∧ sense true = .reversal) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 42).take 4 = ["המתהפכות", "עליו", "מרעה", "לטובה"]) ∧
    (improves a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThePlacesAndYearsOfLife
