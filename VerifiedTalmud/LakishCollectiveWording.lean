import VerifiedTalmud.Catalog
/-! 86b:36. Holding the date fixed across couples, separate declarations remain separate forms. The husbands jointly declare the divorces in the plural. This classifies wording only. The continuation is 87a:1. -/
namespace Talmud.LakishCollectiveWording
open Catalog

def words : List String := ["וריש", "לקיש", "אמר"]

def context87ap1 : List String := ["אפילו", "זמן", "אחד", "לכולן", "נמי", "הוי", "טופס", "אלא", "היכי", "דמי", "כלל", "דכתב", "אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו", "פלונית", "ופלונית"]
def collective (jointDeclaration : Bool) : Bool := jointDeclaration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["וריש", "לקיש", "אמר"]) ∧
    ((context87ap1.drop 0).take 19 = ["אפילו", "זמן", "אחד", "לכולן", "נמי", "הוי", "טופס", "אלא", "היכי", "דמי", "כלל", "דכתב", "אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו", "פלונית", "ופלונית"] ∧ (collective false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (jointDeclaration : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 3 = ["וריש", "לקיש", "אמר"]) ∧
    ((context87ap1.drop 0).take 19 = ["אפילו", "זמן", "אחד", "לכולן", "נמי", "הוי", "טופס", "אלא", "היכי", "דמי", "כלל", "דכתב", "אנו", "פלוני", "ופלוני", "גירשנו", "נשותינו", "פלונית", "ופלונית"] ∧ (collective jointDeclaration = true ↔ jointDeclaration = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases jointDeclaration <;> decide

end Talmud.LakishCollectiveWording
