import VerifiedTalmud.Catalog
/-! 55b:20. Rabbi Shmuel bar Naḥmani reports it. In the name of Rabbi Yonatan (the Amora, Rabbi Shmuel bar Naḥmani’s teacher), not the reverse. -/
namespace Talmud.ShmuelBarNahmaniCitesYonatan
open Catalog

def words : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "כל", "האומר"]

abbrev cites (reporter author : Person) : Bool := decide (reporter = «rabbi-shmuel-b-nahmani») && decide (author = «rabbi-yonatan»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 5).take 1 = ["יונתן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) ∧
    (cites «rabbi-shmuel-b-nahmani» «rabbi-yonatan» = true ∧ cites «rabbi-yonatan» «rabbi-yonatan» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 6).take 2 = ["כל", "האומר"]) ∧
    (cites «rabbi-yonatan» «rabbi-shmuel-b-nahmani» = false ∧ cites «rabbi-shmuel-b-nahmani» «rabbi-shmuel-b-nahmani» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelBarNahmaniCitesYonatan
