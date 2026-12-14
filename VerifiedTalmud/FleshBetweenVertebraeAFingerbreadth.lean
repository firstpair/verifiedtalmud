import VerifiedTalmud.Catalog
/-! 40a:4. Rav Naḥman bar Yitzḥak, or some say Rav Huna bar Natan (catalogued as rav-huna-b-rav-natan), apply the fingerbreadth of a quarter handbreadth; the model divides a handbreadth into four. It is the full fingerbreadth of flesh between one vertebra and the next; less than one quarter of a handbreadth is not a full finger. -/
namespace Talmud.FleshBetweenVertebraeAFingerbreadth
open Catalog

def words : List String := ["רב", "נחמן", "בר", "יצחק", "ואי", "תימא", "רב", "הונא", "בר", "נתן", "לאותה", "ששנינו", "שיש", "בשר", "בין", "חוליא", "לחוליא", "מלא", "אצבע:"]

abbrev fingerOf (handbreadth : Nat) : Nat := handbreadth / 4

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 0).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-huna-b-rav-natan» then decide ((words.drop 6).take 4 = ["רב", "הונא", "בר", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 0).take 10 = ["רב", "נחמן", "בר", "יצחק", "ואי", "תימא", "רב", "הונא", "בר", "נתן"]) ∧
    (fingerOf 4 = 1 ∧ fingerOf 8 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 12).take 6 = ["שיש", "בשר", "בין", "חוליא", "לחוליא", "מלא"]) ∧
    (fingerOf 3 = 0 ∧ fingerOf 4 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FleshBetweenVertebraeAFingerbreadth
