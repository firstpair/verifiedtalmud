import VerifiedTalmud.Catalog
/-! 116a:27. The first quotation uses the verb for being. Both clauses deny that spirit remained. The second quotation uses the verb for rising. The speaker is identified in 116a:26. -/
namespace Talmud.RahabAndTheJordanWording
open Catalog

def words : List String := ["מאי", "שנא", "התם", "דאמר", "(ליה)", "(יהושע", "ה,", "א)", "ולא", "היה", "בם", "עוד", "רוח", "ומ\"ש", "הכא", "דקאמר", "(יהושע", "ב,", "יא)", "ולא", "קמה", "עוד", "רוח", "באיש"]

def context116ap26 : List String := ["ר\"א", "אומר", "קריעת", "ים", "סוף", "שמע", "ובא", "שנא'", "(יהושע", "ה,", "א)", "ויהי", "כשמוע", "כל", "מלכי", "האמורי", "ואף", "רחב", "הזונה", "אמרה", "לשלוחי", "יהושע", "(יהושע", "ב,", "י)", "כי", "שמענו", "את", "אשר", "הוביש", "ה'", "את", "מי", "ים", "סוף"]
inductive Report where
  | jordan | rahab
  deriving DecidableEq
def spiritVerb : Report → String
  | .jordan => "היה"
  | .rahab => "קמה"
def inPassage (p : Person) : Bool :=
  if p = «rahab» then decide ((context116ap26.drop 17).take 2 = ["רחב", "הזונה"]) else
  false

theorem textualCase  :
    (inPassage «rahab» = true ∧
     (words.drop 8).take 5 = ["ולא", "היה", "בם", "עוד", "רוח"]) ∧
    (spiritVerb .jordan = "היה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Report) :
    (inPassage «rahab» = true ∧
     (words.drop 19).take 5 = ["ולא", "קמה", "עוד", "רוח", "באיש"]) ∧
    (spiritVerb r = "קמה" ↔ r = .rahab) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RahabAndTheJordanWording
