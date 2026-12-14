import VerifiedTalmud.Catalog
/-! 164a:12. The first flag marks Rabbi Ḥanina ben Gamliel’s view, the second signatures inside; he holds it valid, since it can be untied into an ordinary document. Rabbi Yehuda HaNasi objects to Rabbi Ḥanina ben Gamliel; without his view (first flag false) a tied document signed inside (second flag true) is not valid. -/
namespace Talmud.TiedDocumentSignedInside
open Catalog

def words : List String := ["רבי", "חנינא", "בן", "גמליאל", "אומר", "מקושר", "וכו':", "השיב", "רבי", "לדברי", "ר'", "חנינא", "בן", "גמליאל"]

abbrev tiedValid (followsHanina signedInside : Bool) := !signedInside || followsHanina

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 0).take 5 = ["רבי", "חנינא", "בן", "גמליאל", "אומר"]) else
  if p = «rabi» then decide ((words.drop 7).take 3 = ["השיב", "רבי", "לדברי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 0).take 6 = ["רבי", "חנינא", "בן", "גמליאל", "אומר", "מקושר"]) ∧
    (tiedValid true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 7).take 3 = ["השיב", "רבי", "לדברי"]) ∧
    (tiedValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TiedDocumentSignedInside
