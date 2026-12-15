import VerifiedTalmud.Catalog
/-! 98a:7–8. A man holding the orphans’ coral assessed it for himself at four hundred zuz and took it; it rose to six hundred. The model takes the gain as the later value less his own assessment. Rabbi Ammi asked: who assessed it for you? Without an assessment by the court the man never acquired the coral, so the rise belongs to the orphans. The flag marks a court assessment; the man had none. -/
namespace Talmud.CoralTheGuardianAssessedForHimself
open Catalog

def paragraph7 : List String := ["כי", "האי", "דההוא", "גברא", "דאפקידו", "גביה", "כיסתא", "דיתמי", "אזל", "שמה", "לנפשיה", "בארבע", "מאה", "זוזי", "אייקר", "קם", "בשית", "מאה"]
def paragraph8 : List String := ["אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה", "מאן", "שם", "לך"]

def words : List String := paragraph7 ++ paragraph8
abbrev gain (assessed later : Nat) : Nat := later - assessed
abbrev acquiredBy (p : Person) (courtAssessed : Bool) : Bool := decide (p = «rabbi-ammi») && courtAssessed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 20).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 8).take 10 = ["אזל", "שמה", "לנפשיה", "בארבע", "מאה", "זוזי", "אייקר", "קם", "בשית", "מאה"]) ∧
    (gain 400 n = 200 ↔ n = 600) := by
  refine ⟨by decide, ?_⟩
  unfold gain
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 9 = ["אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה", "מאן", "שם", "לך"]) ∧
    (acquiredBy «rabbi-ammi» c = c ∧ acquiredBy «rabbi-ammi» false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CoralTheGuardianAssessedForHimself
