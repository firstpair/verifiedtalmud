import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 20a:11. Ami bar Avin and Rav Ḥananya bar Avin are distinct speakers with the same patronymic. This does not establish kinship. The final words introduce a statement shared by both speakers. The explanation itself follows outside this fragment. -/
namespace Talmud.TwoSonsOfAvinSpeakTogether
open Catalog

def words : List String := ["אמי", "בר", "אבין", "ורב", "חנניא", "בר", "אבין", "דאמרי", "תרווייהו"]

abbrev joint : List Person := [«ami-b-avin»,«rav-hananya-b-avin»]
abbrev patronymic (startAt : Nat) := (words.drop startAt).take 2

def inPassage (p : Person) : Bool :=
  if p = «ami-b-avin» then decide ((words.drop 0).take 3 = ["אמי", "בר", "אבין"]) else
  if p = «rav-hananya-b-avin» then decide ((words.drop 3).take 4 = ["ורב", "חנניא", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «ami-b-avin» = true ∧
     inPassage «rav-hananya-b-avin» = true ∧
     (words.drop 0).take 7 = ["אמי", "בר", "אבין", "ורב", "חנניא", "בר", "אבין"]) ∧
    (joint.Nodup ∧ patronymic 1 = patronymic 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ami-b-avin» = true ∧
     inPassage «rav-hananya-b-avin» = true ∧
     (words.drop 7).take 2 = ["דאמרי", "תרווייהו"]) ∧
    (joint.length = 2 ∧ words.drop 7 = ["דאמרי","תרווייהו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoSonsOfAvinSpeakTogether
