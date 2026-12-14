import VerifiedTalmud.Catalog
/-! 7b:11. The first flag says the town is near the border, the second that the ruling follows the Rabbis. Rabban Shimon ben Gamliel, the Tanna of the baraita (taken as Rabban Shimon ben Gamliel II), requires a wall only near the border. For the Rabbis troops may come at any time, so every town is compelled; only Rabban Shimon ben Gamliel exempts an inland town. -/
namespace Talmud.WallOnlyForABorderTown
open Catalog

def words : List String := ["כופין", "אותו", "לבנות", "לעיר", "כו':", "(ת\"ר", "כופין", "אותו", "לעשות", "לעיר", "דלתים", "ובריח)", "ורבן", "שמעון", "בן", "גמליאל", "אומר", "לא", "כל", "העיירות", "ראויות", "לחומה", "אלא", "עיר", "הסמוכה", "לספר", "ראויה", "לחומה", "ושאינה", "סמוכה", "לספר", "אינה", "ראויה", "לחומה", "ורבנן", "זימנין", "דמקרו", "ואתי", "גייסא"]

abbrev compelledToBuildWall (nearBorder rabbanView : Bool) : Bool := nearBorder || rabbanView

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 13).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 22).take 6 = ["אלא", "עיר", "הסמוכה", "לספר", "ראויה", "לחומה"]) ∧
    (compelledToBuildWall true false = true ∧ compelledToBuildWall false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 34).take 5 = ["ורבנן", "זימנין", "דמקרו", "ואתי", "גייסא"]) ∧
    (compelledToBuildWall a b = false ↔ (a = false ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WallOnlyForABorderTown
