import VerifiedTalmud.Catalog
/-! 41a:18–19. The first flag marks the verdict of stoning, the second slaughter before the verdict. “The owner of the ox is clean” forbids benefit once the verdict is given. As one says, so-and-so went out clean of his property and has no benefit from it at all. Before any verdict the owner is not affected. -/
namespace Talmud.BenZomaOwnerClearOfTheOx
open Catalog

def paragraph18 : List String := ["אין", "לי", "אלא", "באכילה", "בהנאה", "מנין", "ת\"ל", "(שמות", "כא,", "כח)", "ובעל", "השור", "נקי"]
def paragraph19 : List String := ["מאי", "משמע", "שמעון", "בן", "זומא", "אומר", "כאדם", "שאומר", "לחבירו", "יצא", "איש", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]

def words : List String := paragraph18 ++ paragraph19
abbrev ownerMayBenefit (verdictGiven slaughteredBefore : Bool) := !verdictGiven || slaughteredBefore

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-zoma» then decide ((words.drop 15).take 3 = ["שמעון", "בן", "זומא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 10).take 3 = ["ובעל", "השור", "נקי"]) ∧
    (ownerMayBenefit v true = true ∧ ownerMayBenefit true false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-b-zoma» = true ∧
     (words.drop 22).take 11 = ["יצא", "איש", "פלוני", "נקי", "מנכסיו", "ואין", "לו", "בהם", "הנאה", "של", "כלום"]) ∧
    (ownerMayBenefit false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BenZomaOwnerClearOfTheOx
