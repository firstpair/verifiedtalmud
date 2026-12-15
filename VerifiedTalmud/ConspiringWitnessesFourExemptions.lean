import VerifiedTalmud.Catalog
/-! 2b:8–9. The flag marks the view reported in the name of Rabbi Akiva, who adds a fifth: they do not pay on their own admission. The first four are status of a divorcée’s son, exile, ransom and being sold as a slave. The first flag marks one who needs atonement, the second the owner of the ox that killed. The Sages hold the ransom is atonement, and the witnesses need none, so they never pay it. -/
namespace Talmud.ConspiringWitnessesFourExemptions
open Catalog

def paragraph8 : List String := ["ת\"ר", "ד'", "דברים", "נאמרו", "בעדים", "זוממין", "אין", "נעשין", "בן", "גרושה", "ובן", "חלוצה", "ואין", "גולין", "לערי", "מקלט", "ואין", "משלמין", "את", "הכופר", "ואין", "נמכרין", "בעבד", "עברי", "משום", "ר\"ע", "אמרו", "אף", "אין", "משלמין", "ע\"פ", "עצמן"]
def paragraph9 : List String := ["אין", "נעשין", "בן", "גרושה", "ובן", "חלוצה", "כדאמרן", "ואין", "גולין", "לערי", "מקלט", "כדאמרן", "ואין", "משלמין", "את", "הכופר", "קסברי", "כופרא", "כפרה", "והני", "לאו", "בני", "כפרה", "נינהו"]

def words : List String := paragraph8 ++ paragraph9
abbrev exemptions (akivaView : Bool) : Nat := if akivaView then 5 else 4
abbrev paysRansom (needsAtonement oxOwner : Bool) : Bool := needsAtonement && oxOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 24).take 3 = ["משום", "ר\"ע", "אמרו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 5 = ["ד'", "דברים", "נאמרו", "בעדים", "זוממין"]) ∧
    (exemptions false = 4 ∧ exemptions true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 48).take 8 = ["קסברי", "כופרא", "כפרה", "והני", "לאו", "בני", "כפרה", "נינהו"]) ∧
    (paysRansom false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.ConspiringWitnessesFourExemptions
