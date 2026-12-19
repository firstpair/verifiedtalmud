import VerifiedTalmud.Catalog
/-! 9b:31. This introductory clause assigns the report to Rabbi Shmuel bar Naḥmani. It ends before the content of the saying. Rabbi Yoḥanan is the cited authority. Interchanging the two names changes the attribution. -/
namespace Talmud.ShmuelReportsYohananOnPsalms
open Catalog

def words : List String := ["דאמר", "ר'", "שמואל", "בר", "נחמני", "אמר", "רבי", "יוחנן"]

def reportsFrom (speaker authority : Person) : Bool :=
  decide (speaker = «rabbi-shmuel-b-nahmani» ∧ authority = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 4 = ["ר'", "שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["דאמר", "ר'", "שמואל", "בר", "נחמני"]) ∧
    (reportsFrom «rabbi-shmuel-b-nahmani» «rabbi-yochanan-b-napacha» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["אמר", "רבי", "יוחנן"]) ∧
    (reportsFrom «rabbi-yochanan-b-napacha» «rabbi-shmuel-b-nahmani» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelReportsYohananOnPsalms
