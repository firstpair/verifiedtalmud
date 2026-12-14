import VerifiedTalmud.Catalog
/-! 71b:10–11. The flags mark circumcision and sprinkling. An uncircumcised man may receive the sprinkling; to eat the Paschal lamb he needs both, in either order. Weary from the journey, they were circumcised only on the eleventh; the sprinkling then came while they were uncircumcised. -/
namespace Talmud.SprinkledWhileUncircumcised
open Catalog

def paragraph10 : List String := ["אמר", "ר'", "יוחנן", "משום", "רבי", "בנאה", "ערל", "מקבל", "הזאה", "שכן", "מצינו", "באבותינו", "שקבלו", "הזאה", "כשהן", "ערלים", "שנאמר", "(יהושע", "ד,", "יט)", "והעם", "עלו", "מן", "הירדן", "בעשור", "לחדש", "הראשון"]
def paragraph11 : List String := ["בעשרה", "לא", "מהילי", "משום", "חולשא", "דאורחא", "הזאה", "אימת", "עביד", "להו", "לאו", "כשהן", "ערלים"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayEatPesach (circumcised sprinkled : Bool) : Bool := circumcised && sprinkled
abbrev circumcisedOn (weary : Bool) : Nat := if weary then 11 else 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "ר'", "יוחנן", "משום"]) else
  if p = «rabbi-bannaah» then decide ((words.drop 3).take 3 = ["משום", "רבי", "בנאה"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 6).take 3 = ["ערל", "מקבל", "הזאה"]) ∧
    (mayEatPesach true true = true ∧ (mayEatPesach c s = true → c = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-bannaah» = true ∧
     (words.drop 27).take 6 = ["בעשרה", "לא", "מהילי", "משום", "חולשא", "דאורחא"]) ∧
    (circumcisedOn true = 11 ∧ circumcisedOn false = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinkledWhileUncircumcised
