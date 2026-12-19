import VerifiedTalmud.Catalog
/-! 45b:13. The answer at 45b:15 needs a male animal and its young for comparison with a father and sons in priestly service. Ḥananya includes male parents. The comparison depends on the male parent. The two views agree about female parents. -/
namespace Talmud.ParentAndYoungComparison
open Catalog

def words : List String := ["גמ׳", "ואלו", "כשירין", "באדם", "מאי", "באותו", "ואת", "בנו"]

def context45bp15 : List String := ["לעולם", "אהרן", "ובניו", "דכוותה", "הכא", "תייש", "ובנו", "אמרי", "במערבא", "משמיה", "דר'", "יוסי", "בר", "אבין", "עדא", "אמרה", "חנניה", "היא", "דתניא", "אותו", "ואת", "בנו", "נוהג", "בנקבות", "ואינו", "נוהג", "בזכרים", "חנניה", "אומר", "נוהג", "בזכרים", "ובנקבות:"]
def covered (hananya maleParent : Bool) := hananya || !maleParent
def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((context45bp15.drop 1).take 1 = ["אהרן"]) else
  if p = «hananyah» then decide ((context45bp15.drop 27).take 2 = ["חנניה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     inPassage «hananyah» = true ∧
     (words.drop 4).take 4 = ["מאי", "באותו", "ואת", "בנו"]) ∧
    (covered true true = true ∧ covered false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (male : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «hananyah» = true ∧
     (words.drop 1).take 3 = ["ואלו", "כשירין", "באדם"]) ∧
    (covered true male ≠ covered false male ↔ male = true) := by
  refine ⟨by decide, ?_⟩
  cases male <;> decide

end Talmud.ParentAndYoungComparison
