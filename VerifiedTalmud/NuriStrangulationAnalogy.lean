import VerifiedTalmud.Catalog
/-! 84a:14. Code stoning as zero and strangulation as one. A true flag selects Rabbi Yoḥanan ben Nuri. The first view is cited by abbreviation. Both argue from the same verse about the prophet. -/
namespace Talmud.NuriStrangulationAnalogy
open Catalog

def words : List String := ["ר\"ע", "אומר", "נאמר", "כאן", "והזר", "הקרב", "יומת", "ונאמר", "להלן", "(דברים", "יג,", "ו)", "והנביא", "ההוא", "או", "חולם", "החלום", "ההוא", "יומת", "מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה", "רבי", "יוחנן", "בן", "נורי", "אומר", "מה", "להלן", "בחנק", "אף", "כאן", "בחנק"]

abbrev penalty (nuri : Bool) : Nat := if nuri then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 26).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 19).take 6 = ["מה", "להלן", "בסקילה", "אף", "כאן", "בסקילה"]) ∧
    (penalty v = 0 ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 30).take 6 = ["מה", "להלן", "בחנק", "אף", "כאן", "בחנק"]) ∧
    (penalty a = penalty b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.NuriStrangulationAnalogy
