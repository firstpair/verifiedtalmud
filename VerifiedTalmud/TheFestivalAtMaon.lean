import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 139a:22. Rabbi Yehuda bar Sheilat reports Rabbi Asi’s account from Maon. The continuation on 139b explicitly leaves the order uncertain. Use consecutive day numbers. The two days cannot coincide, nor can a day intervene. -/
namespace Talmud.TheFestivalAtMaon
open Catalog

def words : List String := ["איני", "והאמר", "רבי", "יהודה", "בר", "שילת", "אמר", "רבי", "אסי", "עובדא", "הוה", "בבי", "כנישתא", "דמעון", "ביום", "טוב", "הסמוך", "לשבת"]

abbrev adjacent113 (festival sabbath : Nat) := festival + 1 = sabbath ∨ sabbath + 1 = festival

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-bar-sheilat» then decide ((words.drop 2).take 4 = ["רבי", "יהודה", "בר", "שילת"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-yehuda-bar-sheilat» = true ∧
     (words.drop 9).take 9 = ["עובדא", "הוה", "בבי", "כנישתא", "דמעון", "ביום", "טוב", "הסמוך", "לשבת"]) ∧
    (adjacent113 d (d+1) ∧ adjacent113 (d+1) d) := by
  refine ⟨by decide, ?_⟩
  unfold adjacent113
  omega

theorem consequence (f s : Nat) :
    (inPassage «rabbi-yehuda-bar-sheilat» = true ∧
     (words.drop 14).take 4 = ["ביום", "טוב", "הסמוך", "לשבת"]) ∧
    (adjacent113 f s → f ≠ s ∧ f < s+2 ∧ s < f+2) := by
  refine ⟨by decide, ?_⟩
  unfold adjacent113
  omega

end Talmud.TheFestivalAtMaon
