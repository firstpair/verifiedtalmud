import VerifiedTalmud.Catalog
import VerifiedTalmud.GallbladderSealedByTheLiver
/-! 43a:4. Rabbi Yitzḥak bar Yosef transmits Rabbi Yoḥanan’s five reports in paragraphs 5, 6, 7, 9 and 10. Paragraph 8 interrupts with an objection. The final mnemonic marker is outside the count. Compare the prefixed mnemonic forms with the organ words in the two cited paragraphs. -/
namespace Talmud.FiveCuesForYitzhaksReports
open Catalog

def words : List String := ["(הלכות", "חבר", "כזית", "מרה", "וקורקבן", "סימן)"]

abbrev sequence1627 : List Nat := [5,6,7,9,10]
abbrev lastTwo1627 := (Talmud.GallbladderSealedByTheLiver.paragraph9[8]?, Talmud.GallbladderSealedByTheLiver.paragraph10[9]?)
def inPassage (p : Person) : Bool := [«rav-yitzhak-b-yosef»,«rabbi-yochanan-b-napacha»].contains p

theorem textualCase  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["(הלכות", "חבר", "כזית", "מרה", "וקורקבן", "סימן)"]) ∧
    (words.length = sequence1627.length + 1 ∧ sequence1627.Nodup ∧ 8 ∉ sequence1627) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 2 = ["מרה", "וקורקבן"]) ∧
    (lastTwo1627 = (some "מרה", some "הקורקבן") ∧ sequence1627.drop 3 = [9,10]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveCuesForYitzhaksReports
