import VerifiedTalmud.Catalog
/-! 4a:6. Follow the aligned contrast between removing the added extension and lifting the underlying pre-year restriction as well. Yohanan reports the latter. Both readings concern only the time before the Sabbatical Year. The Torah basis is the explanation given for the repeal. -/
namespace Talmud.YohananOnGamlielsCourtAndTheEarlierBoundary
open Catalog

def words : List String := ["ור'", "יוחנן", "אמר", "רבן", "גמליאל", "ובית", "דינו", "מדאורייתא", "בטיל", "להו"]

abbrev account := («rabbi-yochanan-b-napacha»,«rabban-gamliel»)
inductive Layer where | extension | original | seventhYear deriving DecidableEq
abbrev lifted (full : Bool) (l : Layer) := l == .extension || (full && l == .original)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ור'", "יוחנן"]) else
  if p = «rabban-gamliel» then decide ((words.drop 3).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase (l : Layer) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 7 = ["ור'", "יוחנן", "אמר", "רבן", "גמליאל", "ובית", "דינו"] ∧
     (words.drop 7).take 3 = ["מדאורייתא", "בטיל", "להו"]) ∧
    (account = («rabbi-yochanan-b-napacha»,«rabban-gamliel») ∧ (lifted true l ≠ lifted false l ↔ l = .original)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 7).take 3 = ["מדאורייתא", "בטיל", "להו"]) ∧
    (lifted f .seventhYear = false ∧ lifted f .extension = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YohananOnGamlielsCourtAndTheEarlierBoundary
