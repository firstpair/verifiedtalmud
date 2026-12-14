import VerifiedTalmud.Catalog
/-! 44b:7. Terms: 0 an optional war, 1 a war of mitzva, 2 an obligatory war. What the Rabbis call optional Rabbi Yehuda calls a mitzva, and only that war has exemptions. What the Rabbis call a mitzva Rabbi Yehuda calls obligatory; everyone goes out, so no exemptions apply. -/
namespace Talmud.WarsOfPermissionAndObligation
open Catalog

def words : List String := ["בד\"א", "במלחמות", "הרשות", "כו'", "א\"ר", "יוחנן", "רשות", "דרבנן", "זו", "היא", "מצוה", "דרבי", "יהודה", "מצוה", "דרבנן", "זו", "היא", "חובה", "דרבי", "יהודה"]

abbrev exemptionsApply (term : Nat) (yehuda : Bool) : Bool := term == (if yehuda then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["יוחנן", "רשות"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 3 = ["דרבי", "יהודה", "מצוה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 7 = ["רשות", "דרבנן", "זו", "היא", "מצוה", "דרבי", "יהודה"]) ∧
    (exemptionsApply 0 false = true ∧ exemptionsApply 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 7 = ["מצוה", "דרבנן", "זו", "היא", "חובה", "דרבי", "יהודה"]) ∧
    (exemptionsApply 1 false = false ∧ exemptionsApply 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WarsOfPermissionAndObligation
