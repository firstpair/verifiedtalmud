import VerifiedTalmud.Catalog
/-! 12a:3. At 12a:4 Rabbi Yehuda explains that the court stipulates concerning the offerings, which is why they may be brought on another occasion. The question to Rabbi Shimon at 12a:4 asks for another reason when the court does not stipulate. -/
namespace Talmud.TheRabbisWhoSaidToHim
open Catalog

def words : List String := ["ואלא", "רבנן", "דאמרו", "לו"]

def context12ap4 : List String := ["ממאי", "דר'", "יהודה", "היא", "והכי", "קאמר", "ליה", "בשלמא", "לדידי", "דאמינא", "לב", "ב\"ד", "מתנה", "עליהן", "אמטו", "להכי", "יקרבו", "אלא", "לדידך", "דאמרת", "לא", "אמאי", "יקרבו"]
abbrev allowed2166 (stipulation otherReason : Bool) := stipulation || otherReason
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context12ap4.drop 1).take 2 = ["דר'", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ואלא", "רבנן", "דאמרו", "לו"]) ∧
    (allowed2166 true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 3 = ["רבנן", "דאמרו", "לו"]) ∧
    (allowed2166 false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.TheRabbisWhoSaidToHim
