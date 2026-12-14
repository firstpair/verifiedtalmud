import VerifiedTalmud.Catalog
/-! 6a:14–15. Rabbi Ya’akov reports in Rabbi Yoḥanan’s name that workers are cheap then. The flags say it is the intermediate days and that wages are low. Rabbi Ya’akov has namesakes and is not linked. The first flag says the wages come from the Temple chamber, the second that labour is cheap. If the owners paid, the cost would not concern the court, so the reason implies payment from the chamber. The alternative attribution to Rav Mesharshiya is not linked. -/
namespace Talmud.WagesForUprootingDiverseKinds
open Catalog

def paragraph14 : List String := ["מאי", "שנא", "בחולו", "של", "מועד", "דנפקינן", "אמר", "רבי", "יעקב", "אמר", "רבי", "יוחנן", "משום", "שכר", "פעולה", "דמוזלי", "גבן"]
def paragraph15 : List String := ["אמר", "רב", "זביד", "ואיתימא", "רב", "משרשיא", "שמע", "מינה", "כי", "יהבינן", "להו", "שכר", "מתרומת", "הלשכה", "יהבינן", "להו", "דאי", "סלקא", "דעתך", "מדידהו", "יהבינן", "להו", "מאי", "נפקא", "לן", "מינייהו", "כל", "כמה", "דבעו", "ליתן", "להו"]

def words : List String := paragraph14 ++ paragraph15
abbrev goOutNow (intermediateDays wagesCheap : Bool) : Bool := intermediateDays && wagesCheap
abbrev cheapnessMatters (fromChamber cheap : Bool) : Bool := fromChamber && cheap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 6 = ["אמר", "רבי", "יעקב", "אמר", "רבי", "יוחנן"]) else
  if p = «rav-zevid» then decide ((words.drop 17).take 3 = ["אמר", "רב", "זביד"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 12).take 5 = ["משום", "שכר", "פעולה", "דמוזלי", "גבן"]) ∧
    (goOutNow true true = true ∧ goOutNow false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zevid» = true ∧
     (words.drop 25).take 8 = ["כי", "יהבינן", "להו", "שכר", "מתרומת", "הלשכה", "יהבינן", "להו"]) ∧
    (cheapnessMatters false c = false ∧ cheapnessMatters true true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WagesForUprootingDiverseKinds
