import VerifiedTalmud.Catalog
/-! 71a:15–16. The first flag marks that the time for circumcision has come, the second marks the strict side of the question. The paragraph leaves the question open. The baraita starts with sons at the preparation and slaves at the eating. The verbal analogy adds the two crossed pairings. -/
namespace Talmud.UncircumcisedInfantAndTerumaOil
open Catalog

def paragraph15 : List String := ["בעי", "רב", "חמא", "בר", "עוקבא", "קטן", "ערל", "מהו", "לסוכו", "בשמן", "של", "תרומה", "ערלות", "שלא", "בזמנה", "מעכבא", "או", "לא", "מעכבא"]
def paragraph16 : List String := ["א\"ר", "זירא", "ת\"ש", "אין", "לי", "אלא", "מילת", "זכריו", "בשעת", "עשיה", "ועבדיו", "בשעת", "אכילה", "מנין", "ליתן", "את", "האמור", "של", "זה", "בזה", "ואת", "האמור", "של", "זה", "בזה", "ת\"ל", "(שמות", "יב,", "מח)", "אז", "אז", "לגזירה", "שוה"]

def words : List String := paragraph15 ++ paragraph16
abbrev barred (timeHasCome strictSide : Bool) := timeHasCome || strictSide

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 2).take 3 = ["חמא", "בר", "עוקבא"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 1 = ["זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 7 = ["ערלות", "שלא", "בזמנה", "מעכבא", "או", "לא", "מעכבא"]) ∧
    (barred false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (stated added : Nat) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 25).take 7 = ["מילת", "זכריו", "בשעת", "עשיה", "ועבדיו", "בשעת", "אכילה"]) ∧
    (stated = 2 → added = 2 → stated + added = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UncircumcisedInfantAndTerumaOil
