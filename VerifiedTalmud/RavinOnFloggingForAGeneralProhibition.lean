import VerifiedTalmud.Catalog
/-! 63a:26–27. None of them carries lashes except vowing in the name of an idol and fulfilling a vow in its name. The flags mark these two and a general prohibition. These too are prohibitions involving no action, for which one is normally not flogged. The first flag marks an action, the second a view that flogs even without one. -/
namespace Talmud.RavinOnFloggingForAGeneralProhibition
open Catalog

def paragraph26 : List String := ["אלא", "כי", "אתא", "רבין", "א\"ר", "אלעזר", "על", "כולן", "אינו", "לוקה", "חוץ", "מן", "הנודר", "בשמו", "והמקיים", "בשמו"]
def paragraph27 : List String := ["מאי", "שנא", "אהנך", "דלא", "לקי", "דהוה", "ליה", "לאו", "שבכללות", "הני", "נמי", "לאו", "שאין", "בו", "מעשה", "נינהו"]

def words : List String := paragraph26 ++ paragraph27
abbrev flogged (byName general : Bool) : Bool := byName || !general
abbrev floggedAct (action lenient : Bool) : Bool := action || lenient

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 3).take 1 = ["רבין"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 10 = ["על", "כולן", "אינו", "לוקה", "חוץ", "מן", "הנודר", "בשמו", "והמקיים", "בשמו"]) ∧
    (flogged true true = true ∧ flogged false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 25).take 7 = ["הני", "נמי", "לאו", "שאין", "בו", "מעשה", "נינהו"]) ∧
    (floggedAct false false = false ∧ floggedAct true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RavinOnFloggingForAGeneralProhibition
