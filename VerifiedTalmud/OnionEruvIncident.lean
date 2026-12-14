import VerifiedTalmud.Catalog
/-! 29a:18. Take the number from the teaching quoted at the start of the paragraph. The Sabbath limit of two thousand cubits is assumed from elsewhere. The story states only the four cubits. -/
namespace Talmud.OnionEruvIncident
open Catalog

def words : List String := ["אמר", "מר", "זיתים", "ובצלים", "כדי", "לאכול", "בהן", "מזון", "שתי", "סעודות", "ובבצלים", "מי", "מערבין", "והתניא", "אמר", "ר'", "שמעון", "בן", "אלעזר", "פעם", "אחת", "שבת", "רבי", "מאיר", "בערדיסקא", "ובא", "אדם", "אחד", "לפניו", "אמר", "לו", "ר'", "עירבתי", "בבצלים", "לטיבעין", "והושיבו", "ר'", "מאיר", "בארבע", "אמות", "שלו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 16).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 1 = ["מאיר"]) else
  false

theorem textualCase (m h : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 6 = ["כדי", "לאכול", "בהן", "מזון", "שתי", "סעודות"]) ∧
    (m = 2 → 2*h = m → h = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Nat) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 38).take 3 = ["בארבע", "אמות", "שלו"]) ∧
    (c = 4 → 2000 - c = 1996) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OnionEruvIncident
