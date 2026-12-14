import VerifiedTalmud.Catalog
/-! 72b:1. The first flag marks circumcision, the second that it took place today. The child circumcised today (Rav Adda bar Ahava, named before this paragraph) sits in Abraham’s lap. The first flag marks a great sage’s death, the second a successor’s birth on that day. On the day Rabbi died, Rav Yehuda was born: no righteous one departs before another like him is born. -/
namespace Talmud.BornWhenRabbiDied
open Catalog

def words : List String := ["היום", "יושב", "בחיקו", "של", "אברהם", "היום", "נולד", "רב", "יהודה", "בבבל"]

abbrev succession (sageDeparts successorBorn : Bool) := !sageDeparts || successorBorn
abbrev inAbrahamsLap (circumcised dayOfCovenant : Bool) := circumcised && dayOfCovenant

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 2).take 3 = ["בחיקו", "של", "אברהם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 6).take 4 = ["נולד", "רב", "יהודה", "בבבל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 5 = ["היום", "יושב", "בחיקו", "של", "אברהם"]) ∧
    (inAbrahamsLap true true = true ∧ inAbrahamsLap false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 5 = ["היום", "נולד", "רב", "יהודה", "בבבל"]) ∧
    (succession true true = true ∧ succession true false = false ∧ succession false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BornWhenRabbiDied
