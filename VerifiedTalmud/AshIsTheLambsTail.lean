import VerifiedTalmud.Catalog
/-! 58b:15. Rav Yehuda says Ash is Yota; the flags mark the reading “lamb’s tail” and that the star group appears to lack a part. The Gemara prefers the lamb’s tail, not the calf’s head. “Ayish will be comforted for her children” shows that she lacks something and appears so; without that feature the reading would not be preferred. -/
namespace Talmud.AshIsTheLambsTail
open Catalog

def words : List String := ["מאי", "עש", "אמר", "רב", "יהודה", "יותא", "מאי", "יותא", "אמרי", "לה", "זנב", "טלה", "ואמרי", "לה", "רישא", "דעגלא", "ומסתברא", "כמאן", "דאמר", "זנב", "טלה", "דכתיב", "(איוב", "לח,", "לב)", "ועיש", "על", "בניה", "תנחם", "אלמא", "חסרה", "ומתחזיא"]

abbrev preferredReading (lambsTail lackingAndVisible : Bool) : Bool := lambsTail && lackingAndVisible

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 4 = ["אמר", "רב", "יהודה", "יותא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 5 = ["ומסתברא", "כמאן", "דאמר", "זנב", "טלה"]) ∧
    (preferredReading true true = true ∧ preferredReading false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 29).take 3 = ["אלמא", "חסרה", "ומתחזיא"]) ∧
    (preferredReading t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AshIsTheLambsTail
