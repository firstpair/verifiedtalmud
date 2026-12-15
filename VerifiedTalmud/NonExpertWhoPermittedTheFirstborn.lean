import VerifiedTalmud.Catalog
/-! 28b:5. The flags mark an expert examiner and slaughter on his word. A non-expert’s firstborn is buried and he pays from his own funds. The flags mark direct damage and a blemish on the cornea, which may change. The Gemara suggests the case is a corneal blemish, so all agree and it need not follow Rabbi Meir alone. -/
namespace Talmud.NonExpertWhoPermittedTheFirstborn
open Catalog

def words : List String := ["מי", "שאינו", "מומחה", "וראה", "את", "הבכור", "ונשחט", "על", "פיו", "הרי", "זה", "יקבר", "וישלם", "מביתו:", "לימא", "תנן", "סתמא", "כר'", "מאיר", "דלמא", "בדוקין", "שבעין", "ודברי", "הכל:"]

abbrev pays (expert slaughteredOnHisWord : Bool) : Bool := !expert && slaughteredOnHisWord
abbrev needsMeir (directDamage eyeBlemishCase : Bool) : Bool := !directDamage && !eyeBlemishCase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 18).take 1 = ["מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 12 = ["מי", "שאינו", "מומחה", "וראה", "את", "הבכור", "ונשחט", "על", "פיו", "הרי", "זה", "יקבר"]) ∧
    (pays false true = true ∧ pays true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 3 = ["דלמא", "בדוקין", "שבעין"]) ∧
    (needsMeir false true = false ∧ needsMeir false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonExpertWhoPermittedTheFirstborn
