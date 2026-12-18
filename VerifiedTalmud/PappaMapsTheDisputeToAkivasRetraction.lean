import VerifiedTalmud.Catalog
import VerifiedTalmud.PappaOnSusceptibilityBeforeIntent
import VerifiedTalmud.AkivaRetractsOnVillageFat
/-! 128a:12. The aligned conclusion of Rav Pappa’s argument identifies Rabbi Meir with the original teaching and Rabbi Shimon with the retraction. Use the slaughtered case at 128a:10–11. The first flag selects Rabbi Meir. Compare whether prior preparation counts at 128a:9 with the need for new contact in the corresponding teaching. -/
namespace Talmud.PappaMapsTheDisputeToAkivasRetraction
open Catalog

def words : List String := ["מר", "סבר", "לה", "כמעיקרא", "ומר", "סבר", "לה", "כחזרה"]

abbrev counts1640 := Talmud.PappaOnSusceptibilityBeforeIntent.counts
abbrev again1640 := Talmud.AkivaRetractsOnVillageFat.fatNeedsContact
abbrev after1640 (p : Person) := decide (p = «shimon-bar-yochai»)
def inPassage (p : Person) : Bool := [«rav-pappa»,«rabbi-meir»,«shimon-bar-yochai»,«rabbi-akiva»].contains p

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["מר", "סבר", "לה", "כמעיקרא", "ומר", "סבר", "לה", "כחזרה"]) ∧
    (again1640 (after1640 «rabbi-meir») true = false ∧ again1640 (after1640 «shimon-bar-yochai») true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 8 = ["מר", "סבר", "לה", "כמעיקרא", "ומר", "סבר", "לה", "כחזרה"]) ∧
    (counts1640 m true = (!(again1640 (!m) true))) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.PappaMapsTheDisputeToAkivasRetraction
