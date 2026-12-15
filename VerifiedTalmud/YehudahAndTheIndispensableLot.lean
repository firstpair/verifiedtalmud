import VerifiedTalmud.Catalog
/-! 41a:1. The discussion attributes this teaching to Yehuda. The lot alone establishes designation in this comparison and naming alone fails. Vary speech in both directions. The lot remains necessary for the designation considered here. -/
namespace Talmud.YehudahAndTheIndispensableLot
open Catalog

def words : List String := ["סתם", "סיפרא", "מני", "רבי", "יהודה", "וקא", "תני", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת", "אלמא", "הגרלה", "מעכבא", "תיובתא", "דמאן", "דאמר", "הגרלה", "לא", "מעכבא", "תיובתא"]

abbrev designated (lot _speech : Bool) := lot

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]) ∧
    (designated true false = true ∧ designated false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 3 = ["אלמא", "הגרלה", "מעכבא"]) ∧
    (designated l s = true → l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases s <;> decide

end Talmud.YehudahAndTheIndispensableLot
