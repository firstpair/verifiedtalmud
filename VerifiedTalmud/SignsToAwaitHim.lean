import VerifiedTalmud.Catalog
/-! 98a:10. The flags record a generation that dwindles and one beset by many troubles. The same two flags are used. Either sign alone is treated as sufficient. -/
namespace Talmud.SignsToAwaitHim
open Catalog

def words : List String := ["אמר", "ר'", "יוחנן", "אם", "ראית", "דור", "שמתמעט", "והולך", "חכה", "לו", "שנאמר", "(שמואל", "ב", "כב,", "כח)", "ואת", "עם", "עני", "תושיע", "וגו'", "אמר", "רבי", "יוחנן", "אם", "ראית", "דור", "שצרות", "רבות", "באות", "עליו", "כנהר", "חכה", "לו", "שנאמר", "(ישעיהו", "נט,", "יט)", "כי", "יבא", "כנהר", "צר", "(ו)", "רוח", "ה'", "נוססה", "בו", "וסמיך", "ליה", "ובא", "לציון", "גואל"]

abbrev await (dwindling troubled : Bool) := dwindling || troubled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 7 = ["אם", "ראית", "דור", "שמתמעט", "והולך", "חכה", "לו"]) ∧
    (await true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 10 = ["אם", "ראית", "דור", "שצרות", "רבות", "באות", "עליו", "כנהר", "חכה", "לו"]) ∧
    (await d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SignsToAwaitHim
