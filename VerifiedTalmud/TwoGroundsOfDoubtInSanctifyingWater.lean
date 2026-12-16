import VerifiedTalmud.Catalog
/-! 72b:11. The first flag after the opinion records possible uncircumcision. The second records the distinct issue of eligibility raised by Yehuda. The opening opinion rejects only the first of these two cases. Both readings already exclude the first doubt. The additional exclusion affects only a case otherwise passing that test. -/
namespace Talmud.TwoGroundsOfDoubtInSanctifyingWater
open Catalog

def words : List String := ["מיתיבי", "טומטום", "שקידש", "קידושו", "פסול", "מפני", "שהוא", "ספק", "ערל", "וערל", "פסול", "לקדש", "ואנדרוגינוס", "שקידש", "קידושו", "כשר", "רבי", "יהודה", "אומר", "אף", "אנדרוגינוס", "שקידש", "קדושיו", "פסולים", "מפני", "שספק", "אשה", "ואשה", "פסולה", "מלקדש", "קתני", "מיהא", "ערל", "וספק", "ערל", "פסול", "מלקדש"]

abbrev valid124 (yehuda firstDoubt secondDoubt : Bool) := !firstDoubt && !(yehuda && secondDoubt)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 8 = ["טומטום", "שקידש", "קידושו", "פסול", "מפני", "שהוא", "ספק", "ערל"] ∧
     (words.drop 12).take 4 = ["ואנדרוגינוס", "שקידש", "קידושו", "כשר"]) ∧
    (valid124 false true false = false ∧ valid124 false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 8 = ["רבי", "יהודה", "אומר", "אף", "אנדרוגינוס", "שקידש", "קדושיו", "פסולים"] ∧
     (words.drop 32).take 5 = ["ערל", "וספק", "ערל", "פסול", "מלקדש"]) ∧
    (valid124 true a b ≠ valid124 false a b ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoGroundsOfDoubtInSanctifyingWater
