import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 116b:4. The family is named collectively here. Use the five individual identities in the order quoted from Numbers 27:1 in the translation of 120a:4. Count heads of entitlement separately from land values. -/
namespace Talmud.ThreePortionsForFiveDaughters
open Catalog

def words : List String := ["מתני׳", "בנות", "צלפחד", "נטלו", "ג'", "חלקים", "בנחלה", "חלק", "אביהן", "שהיה", "עם", "יוצאי", "מצרים", "וחלקו", "עם", "אחיו", "בנכסי", "חפר", "ושהיה", "בכור", "נוטל", "שני", "חלקים:"]

def family : List Person := [«mahlah», «noa», «hoglah», «milcah-daughter-of-zelophehad», «tirzah»]
def inPassage (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 2).take 1 = ["צלפחד"]) else
  if p = «hepher-father-of-zelophehad» then decide ((words.drop 17).take 1 = ["חפר"]) else
  family.contains p && decide ((words.drop 1).take 2 = ["בנות", "צלפחד"])
def total (father estateShare : Nat) (firstborn : Bool) :=
  father + estateShare + if firstborn then estateShare else 0

theorem textualCase  :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     inPassage «mahlah» = true ∧
     inPassage «noa» = true ∧
     inPassage «hoglah» = true ∧
     inPassage «milcah-daughter-of-zelophehad» = true ∧
     inPassage «tirzah» = true ∧
     (words.drop 1).take 6 = ["בנות", "צלפחד", "נטלו", "ג'", "חלקים", "בנחלה"] ∧
     (words.drop 7).take 6 = ["חלק", "אביהן", "שהיה", "עם", "יוצאי", "מצרים"] ∧
     (words.drop 13).take 5 = ["וחלקו", "עם", "אחיו", "בנכסי", "חפר"]) ∧
    (family.length = 5 ∧ family.Nodup ∧ total 1 1 true = 3 ∧ total 1 1 false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f h : Nat) :
    (inPassage «zelophehad» = true ∧
     inPassage «hepher-father-of-zelophehad» = true ∧
     (words.drop 18).take 5 = ["ושהיה", "בכור", "נוטל", "שני", "חלקים:"]) ∧
    (total f h true = total f h false + h ∧ (total f h true = 2 * total f h false ↔ f = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [total]
  <;> omega

end Talmud.ThreePortionsForFiveDaughters
