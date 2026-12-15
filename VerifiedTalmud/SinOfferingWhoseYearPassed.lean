import VerifiedTalmud.Catalog
/-! 66a:2–3. The flags mark that it is a sin offering and that its first year has passed. Then it is viewed as standing in a cemetery and grazing: it goes to graze. One may not consecrate, valuate or dedicate in the present time: three acts. -/
namespace Talmud.SinOfferingWhoseYearPassed
open Catalog

def paragraph2 : List String := ["ומשום", "גזירה", "ימות", "ועוד", "חטאת", "שעברה", "שנתה", "לרעיה", "אזלא", "דאמר", "ריש", "לקיש", "חטאת", "שעברה", "שנתה", "רואין", "אותה", "כאילו", "היא", "עומדת", "בבית", "הקברות", "ורועה"]
def paragraph3 : List String := ["אלא", "אמר", "רבא", "גזירה", "משום", "תקלה", "(דתנן)", "אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]

def words : List String := paragraph2 ++ paragraph3
abbrev viewedAsInCemetery (sinOffering yearPassed : Bool) : Bool := sinOffering && yearPassed
abbrev banNowadays (consecrate valuate dedicate : Nat) : Nat := consecrate + valuate + dedicate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 2 = ["ריש", "לקיש"]) else
  if p = «rava» then decide ((words.drop 24).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (s y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 8 = ["רואין", "אותה", "כאילו", "היא", "עומדת", "בבית", "הקברות", "ורועה"]) ∧
    (viewedAsInCemetery s y = true ↔ s = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases y <;> decide

theorem consequence (c v d : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 8 = ["אין", "מקדישין", "ואין", "מעריכין", "ואין", "מחרימין", "בזמן", "הזה"]) ∧
    (c = 1 → v = 1 → d = 1 → banNowadays c v d = 3) := by
  refine ⟨by decide, ?_⟩
  unfold banNowadays
  omega

end Talmud.SinOfferingWhoseYearPassed
