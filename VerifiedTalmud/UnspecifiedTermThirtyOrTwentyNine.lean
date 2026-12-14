import VerifiedTalmud.Catalog
/-! 6a:5–7. The flag marks Bar Padda’s view. For Rav Mattana an unspecified term lasts thirty days and its thirtieth day also counts towards the second term, so shaving on day fifty-nine completes both. On day thirty the term is still running for Rav Mattana, so impurity then cancels the tally. Bar Padda’s term ends after twenty-nine days, which is the difficulty the Gemara raises. -/
namespace Talmud.UnspecifiedTermThirtyOrTwentyNine
open Catalog

def paragraph5 : List String := ["תנן", "אם", "גילח", "יום", "ששים", "חסר", "אחד", "יצא", "שיום", "שלשים", "עולה", "לו", "מן", "המנין", "בשלמא", "לרב", "מתנא", "ניחא", "אלא", "לבר", "פדא", "למה", "לי", "הא", "אמר", "שלשים", "חסר", "אחד"]
def paragraph6 : List String := ["אמר", "לך", "אנא", "נמי", "אהא", "סמכי"]
def paragraph7 : List String := ["תנן", "מי", "שאמר", "הריני", "נזיר", "נטמא", "יום", "שלשים", "סותר", "את", "הכל", "בשלמא", "לרב", "מתנא", "ניחא", "אלא", "לבר", "פדא", "קשיא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev termDays (barPadda : Bool) : Nat := if barPadda then 29 else 30

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 15).take 2 = ["לרב", "מתנא"]) else
  if p = «bar-padda» then decide ((words.drop 19).take 2 = ["לבר", "פדא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 1).take 7 = ["אם", "גילח", "יום", "ששים", "חסר", "אחד", "יצא"]) ∧
    (n = termDays false → 2 * n - 1 = 59) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-matenah» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 39).take 6 = ["נטמא", "יום", "שלשים", "סותר", "את", "הכל"]) ∧
    (n = termDays false → 30 ≤ n ∧ termDays true < 30) := by
  refine ⟨by decide, ?_⟩
  intro h
  subst h
  decide

end Talmud.UnspecifiedTermThirtyOrTwentyNine
