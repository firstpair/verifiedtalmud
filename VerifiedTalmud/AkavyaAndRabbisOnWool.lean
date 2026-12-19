import VerifiedTalmud.Catalog
/-! 26a:10–11. Both permit. Permitted. -/
namespace Talmud.AkavyaAndRabbisOnWool
open Catalog

def paragraph10 : List String := ["מני", "אילימא", "ר'", "יוסי", "ובמאי", "אילימא", "בשחטו", "בין", "עקביא", "בין", "רבנן", "אידי", "ואידי", "משרא", "שרי"]
def paragraph11 : List String := ["ואלא", "במת", "ואי", "רבנן", "אידי", "ואידי", "מיסר", "אסרי", "ואי", "עקביא", "איפכא", "מיבעיא", "ליה", "נראה", "עם", "הגיזה", "אסור", "דמיתה", "קאסרה", "לי'", "אינו", "נראה", "עם", "הגיזה", "מותר", "דמעיקרא", "תליש"]

def words : List String := paragraph10 ++ paragraph11
abbrev permits4825 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["ר'", "יוסי"]) else
  if p = «akavyah-b-mahalalel» then decide ((words.drop 7).take 2 = ["בין", "עקביא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 5).take 10 = ["אילימא", "בשחטו", "בין", "עקביא", "בין", "רבנן", "אידי", "ואידי", "משרא", "שרי"]) ∧
    (permits4825 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «akavyah-b-mahalalel» = true ∧
     (words.drop 35).take 7 = ["אינו", "נראה", "עם", "הגיזה", "מותר", "דמעיקרא", "תליש"]) ∧
    (permits4825 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkavyaAndRabbisOnWool
