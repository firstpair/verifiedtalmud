import VerifiedTalmud.Catalog
/-! 66a:12. Order the address from speaker to hearer. The fragment ends before the instruction. Read his son as identifying Hiyya son of Rav. Record kinship from child to parent. -/
namespace Talmud.RavAddressesHisSonHiyya
open Catalog

def words : List String := ["גמ׳", "א\"ל", "רב", "לחייא", "בריה"]

abbrev address := («rav», «rav-hiyya-b-rav»)
abbrev kinship := («rav-hiyya-b-rav», «rav»)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 2).take 1 = ["רב"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 3).take 2 = ["לחייא", "בריה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 2).take 3 = ["רב", "לחייא", "בריה"]) ∧
    (address.1 = «rav» ∧ address.2 = «rav-hiyya-b-rav» ∧ address.1 ≠ address.2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 3).take 2 = ["לחייא", "בריה"]) ∧
    (kinship = address.swap ∧ kinship ≠ address) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavAddressesHisSonHiyya
