import VerifiedTalmud.Catalog
/-! 80a:12. The flags mark Rabban Shimon ben Gamliel’s view and the evidence of herds. Rabbi Yose holds the koy is a creature of its own that the Sages did not classify, so on his view it is not ruled domestic. He cites the house of Dushai, who raised herds of them; the model ties his ruling to that evidence. Rabban Shimon ben Gamliel, a contemporary of Rabbi Yose, is taken as Rabban Shimon ben Gamliel II. -/
namespace Talmud.KoyBetweenBeastAndLivestock
open Catalog

def words : List String := ["כתנאי", "כוי", "זה", "איל", "הבר", "וי\"א", "זה", "הבא", "מן", "התייש", "ומן", "הצבייה", "ר'", "יוסי", "אומר", "כוי", "בריה", "בפני", "עצמה", "היא", "ולא", "הכריעו", "בה", "חכמים", "אם", "מין", "חיה", "אם", "מין", "בהמה", "רבן", "שמעון", "בן", "גמליאל", "אומר", "מין", "בהמה", "היא", "ושל", "בית", "דושאי", "היו", "מגדלין", "מהן", "עדרים", "עדרים"]

abbrev ruledDomestic (byRSBG herdsRaised : Bool) : Bool := byRSBG && herdsRaised

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 12).take 3 = ["ר'", "יוסי", "אומר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 30).take 5 = ["רבן", "שמעון", "בן", "גמליאל", "אומר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 10 = ["ולא", "הכריעו", "בה", "חכמים", "אם", "מין", "חיה", "אם", "מין", "בהמה"]) ∧
    (ruledDomestic false h = false ∧ ruledDomestic true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 35).take 11 = ["מין", "בהמה", "היא", "ושל", "בית", "דושאי", "היו", "מגדלין", "מהן", "עדרים", "עדרים"]) ∧
    (ruledDomestic true true = true ∧ ruledDomestic b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.KoyBetweenBeastAndLivestock
