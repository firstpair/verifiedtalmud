import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheExplicitExceptionInPesachim
/-! 91b:12. Compare the four introductory words to Pesachim 25a. The match warrants a cross-reference, while the two local Yaakov entries leave personal identity undecided. Translate the composition condition alone for a nonempty group. One member outside the named class removes this particular condition. No claim about actual conduct follows from the count. -/
namespace Talmud.TheCompositionOfThePaschalGroup
open Catalog

def words : List String := ["א\"ר", "יעקב", "א\"ר", "יוחנן", "אין", "עושין", "חבורה", "שכולה", "גרים", "שמא", "ידקדקו", "בו", "ויביאוהו", "לידי", "פסול:"]


def singledOut (members converts : Nat) := 0 < members ∧ converts = members

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-pesachim-91b» then decide ((words.drop 1).take 1 = ["יעקב"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  false

theorem familiarAttribution :
    (inPassage «rabbi-yaakov-pesachim-91b» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["א\"ר", "יעקב", "א\"ר", "יוחנן", "אין", "עושין", "חבורה", "שכולה", "גרים"]) ∧
    (words.take 4 = TheExplicitExceptionInPesachim.chain ∧ words[4]? ≠ TheExplicitExceptionInPesachim.words[4]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem allMembers (n c : Nat) :
    (inPassage «rabbi-yaakov-pesachim-91b» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 11 = ["אין", "עושין", "חבורה", "שכולה", "גרים", "שמא", "ידקדקו", "בו", "ויביאוהו", "לידי", "פסול:"]) ∧
    (0 < n → c ≤ n → (¬singledOut n c ↔ 0 < n-c)) := by
  refine ⟨by decide, ?_⟩
  unfold singledOut
  omega

end Talmud.TheCompositionOfThePaschalGroup
