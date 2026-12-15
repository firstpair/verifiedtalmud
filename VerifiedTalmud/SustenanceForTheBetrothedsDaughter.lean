import VerifiedTalmud.Catalog
/-! 54a:1–2. The first flag marks the side on which the daughter follows her mother, the second that the mother sinned. The mother, who sinned, was penalized; the daughter did not sin. The question stands unresolved (teiku). The flags mark the side that ties sustenance to the ketubba and a completed marriage. If the ketubba was enacted only from marriage, the betrothed woman’s daughter has none. Also teiku. -/
namespace Talmud.SustenanceForTheBetrothedsDaughter
open Catalog

def paragraph1 : List String := ["כיון", "דלית", "לה", "כתובה", "לית", "לה", "מזוני", "או", "דלמא", "אמה", "דעבדא", "איסורא", "קנסוה", "רבנן", "איהי", "דלא", "עבדא", "איסורא", "לא", "קנסוה", "רבנן", "תיקו"]
def paragraph2 : List String := ["בעי", "רבא", "בת", "ארוסה", "יש", "לה", "מזונות", "או", "אין", "לה", "מזונות", "כיון", "דאית", "לה", "כתובה", "אית", "לה", "או", "דלמא", "כיון", "דלא", "תקינו", "רבנן", "כתובה", "עד", "שעת", "נישואין", "לית", "לה", "תיקו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev penaltyPasses (followsMother motherSinned : Bool) : Bool := followsMother && motherSinned
abbrev sustained (byKetubba married : Bool) : Bool := byKetubba || married

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 22).take 2 = ["בעי", "רבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["אמה", "דעבדא", "איסורא", "קנסוה", "רבנן"]) ∧
    (penaltyPasses false s = false ∧ penaltyPasses true true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 41).take 10 = ["כיון", "דלא", "תקינו", "רבנן", "כתובה", "עד", "שעת", "נישואין", "לית", "לה"]) ∧
    (sustained false false = false ∧ sustained true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SustenanceForTheBetrothedsDaughter
