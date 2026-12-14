import VerifiedTalmud.Catalog
/-! 37a:13. The flag marks Rabban Shimon ben Gamliel’s view; the numbers are the value of all the wine and of the libation wine. The first tanna forbids all benefit. All may be sold to a gentile and the proceeds kept, except the value of the libation wine. He is taken as rabban-shimon-b-gamliel-(ii), the Tanna of this mishna. -/
namespace Talmud.LibationWineInTheCistern
open Catalog

def words : List String := ["דתנן", "יין", "נסך", "שנפל", "לבור", "כולו", "אסור", "בהנאה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "ימכר", "כולו", "לעובדי", "כוכבים", "חוץ", "מדמי", "יי\"נ", "שבו:"]

abbrev permittedProceeds (rsgView : Bool) (total libation : Nat) : Nat := if rsgView then total - libation else 0

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 8).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (t l : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 5).take 3 = ["כולו", "אסור", "בהנאה"]) ∧
    (permittedProceeds false t l = 0) := by
  refine ⟨by decide, ?_⟩
  simp [permittedProceeds]

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 13).take 6 = ["ימכר", "כולו", "לעובדי", "כוכבים", "חוץ", "מדמי"]) ∧
    (permittedProceeds true 100 1 = 99) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LibationWineInTheCistern
