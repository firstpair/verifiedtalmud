import VerifiedTalmud.Catalog
/-! 38a:5. Compare the cited collective count in Jeconiah’s exile with the final answer following the exposition. Conditionally model a partition of the collective count. The passage provides no separate subtotals. -/
namespace Talmud.TheThousandInJeconiahsExile
open Catalog

def words : List String := ["דכתיב", "ביה", "בגלות", "יכניה", "(מלכים", "ב", "כד,", "טז)", "החרש", "והמסגר", "אלף", "חרש", "כיון", "שפותחין", "הכל", "נעשו", "כחרשין", "מסגר", "כיון", "שסוגרין", "בהלכה", "שוב", "אין", "פותחין", "וכמה", "היו", "אלף"]

abbrev mentions63 := words.count "אלף"
abbrev together63 (craftsmen smiths : Nat) := craftsmen + smiths = 1000

def inPassage (p : Person) : Bool :=
  if p = «jehoiachin» then decide ((words.drop 3).take 1 = ["יכניה"]) else
  false

theorem textualCase  :
    (inPassage «jehoiachin» = true ∧
     (words.drop 2).take 2 = ["בגלות", "יכניה"] ∧
     (words.drop 8).take 3 = ["החרש", "והמסגר", "אלף"] ∧
     (words.drop 24).take 3 = ["וכמה", "היו", "אלף"]) ∧
    (mentions63 = 2 ∧ words.getLast? = some "אלף") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c s : Nat) :
    (inPassage «jehoiachin» = true ∧
     (words.drop 24).take 3 = ["וכמה", "היו", "אלף"]) ∧
    (together63 c s → c = 1000 → s = 0) := by
  refine ⟨by decide, ?_⟩
  unfold together63
  omega

end Talmud.TheThousandInJeconiahsExile
