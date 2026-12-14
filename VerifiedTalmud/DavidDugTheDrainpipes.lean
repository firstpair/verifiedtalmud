import VerifiedTalmud.Catalog
/-! 53a:13. The flags mark that the foundations were dug and that the divine name had been written on a shard. Before the name was written, the deep rose to flood the world. The flags mark the danger and that the permission was uncertain, since the name would be erased in water. Both together led him to ask. -/
namespace Talmud.DavidDugTheDrainpipes
open Catalog

def words : List String := ["אמר", "ליה", "הואיל", "ואדכרתן", "(מלתא)", "הכי", "אתמר", "בשעה", "שכרה", "דוד", "שיתין", "קפא", "תהומא", "ובעא", "למשטפא", "עלמא", "אמר", "דוד", "מי", "איכא", "דידע", "אי", "שרי", "למכתב", "שם"]

abbrev floods (dugFoundations nameWritten : Bool) : Bool := dugFoundations && !nameWritten
abbrev asksRuling (danger uncertainRule : Bool) : Bool := danger && uncertainRule

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 16).take 4 = ["אמר", "דוד", "מי", "איכא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 7).take 6 = ["בשעה", "שכרה", "דוד", "שיתין", "קפא", "תהומא"]) ∧
    (floods true false = true ∧ floods false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 18).take 7 = ["מי", "איכא", "דידע", "אי", "שרי", "למכתב", "שם"]) ∧
    (asksRuling true true = true ∧ asksRuling d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DavidDugTheDrainpipes
