import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 88a:4. Use the half, third and quarter measures at 87b:19–21 in the order bull, ram and lamb. Use the Elazar spelling here and leave the Eliezer spelling at 87b:21 open. Assume exact integral graduations. Whenever the three fractions are representable, the marks are strictly ordered. -/
namespace Talmud.GraduationsOnTheHin
open Catalog

def words : List String := ["ר'", "אלעזר", "בר'", "צדוק", "אומר", "שנתות", "היו", "בהין", "וכו':"]

abbrev marks1685 (hin bull ram lamb : Nat) := 2*bull = hin ∧ 3*ram = hin ∧ 4*lamb = hin

def inPassage (p : Person) : Bool :=
  if p = «elazar-ben-tzadok-unspecified» then decide ((words.drop 0).take 4 = ["ר'", "אלעזר", "בר'", "צדוק"]) else
  false

theorem textualCase (b r l : Nat) :
    (inPassage «elazar-ben-tzadok-unspecified» = true ∧
     (words.drop 5).take 3 = ["שנתות", "היו", "בהין"]) ∧
    (marks1685 96 b r l ↔ b = 48 ∧ r = 32 ∧ l = 24) := by
  refine ⟨by decide, ?_⟩
  unfold marks1685
  omega

theorem consequence (h b r l : Nat) :
    (inPassage «elazar-ben-tzadok-unspecified» = true ∧
     (words.drop 0).take 8 = ["ר'", "אלעזר", "בר'", "צדוק", "אומר", "שנתות", "היו", "בהין"]) ∧
    (0 < h → marks1685 h b r l → l < r ∧ r < b ∧ b < h) := by
  refine ⟨by decide, ?_⟩
  unfold marks1685
  omega

end Talmud.GraduationsOnTheHin
