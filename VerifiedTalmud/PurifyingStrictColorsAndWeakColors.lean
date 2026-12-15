import VerifiedTalmud.Catalog
/-! 21a:15. The first flag says the colour is a strict one (red or black), the second that the authority purifies even those. If the Rabbis purify red and black, all the more green and white. The first flag says the author is the Rabbis, the second that the baraita teaches the weaker colours. Teaching them would be pointless for the Rabbis, so it is taken as Rabbi Yehuda’s view, against Rabbi Yoḥanan. Rabbi Yehuda of the mishna is Rabbi Yehuda bar Ilai. -/
namespace Talmud.PurifyingStrictColorsAndWeakColors
open Catalog

def words : List String := ["אילימא", "רבנן", "השתא", "אדומה", "ושחורה", "מטהרי", "רבנן", "ירוקה", "ולבנה", "מיבעיא", "אלא", "לאו", "לרבי", "יהודה", "ופליג"]

abbrev purifies (strict purifiesStrict : Bool) : Bool := purifiesStrict || !strict
abbrev attributed (rabbanan teachesWeak : Bool) : Bool := teachesWeak && !rabbanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 12).take 2 = ["לרבי", "יהודה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 5 = ["השתא", "אדומה", "ושחורה", "מטהרי", "רבנן"]) ∧
    (purifies s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 5 = ["אלא", "לאו", "לרבי", "יהודה", "ופליג"]) ∧
    (attributed true t = false ∧ attributed false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PurifyingStrictColorsAndWeakColors
