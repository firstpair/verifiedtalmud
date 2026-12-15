import VerifiedTalmud.Catalog
/-! 3a:1–2. Represent the first reading by excluding a fortiori punishment and setting aside the alternate warning argument. Treat each alternative as independently sufficient in its own account. No general principle outside this dispute is asserted. -/
namespace Talmud.TwoRoutesBeyondTheHalfSiblingCases
open Catalog

def paragraph1 : List String := ["לאחותו", "שהיא", "בת", "אביו", "ובת", "אמו", "לומר", "שאין", "עונשין", "מן", "הדין"]
def paragraph2 : List String := ["ור'", "יצחק", "סבר", "עונשין", "מן", "הדין", "ואיבעית", "אימא", "יליף", "עונש", "מאזהרה"]

def words : List String := paragraph1 ++ paragraph2
abbrev support (specific inference warning : Bool) := specific || inference || warning

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 11).take 2 = ["ור'", "יצחק"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 11 = ["לאחותו", "שהיא", "בת", "אביו", "ובת", "אמו", "לומר", "שאין", "עונשין", "מן", "הדין"]) ∧
    (support s false false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i w : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 11).take 6 = ["ור'", "יצחק", "סבר", "עונשין", "מן", "הדין"] ∧
     (words.drop 17).take 5 = ["ואיבעית", "אימא", "יליף", "עונש", "מאזהרה"]) ∧
    (support false i w = false ↔ i = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

end Talmud.TwoRoutesBeyondTheHalfSiblingCases
