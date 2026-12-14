import VerifiedTalmud.Catalog
/-! 65a:17–20. One who burns incense to a demon is an idolater, already counted. The first flag is idol worship; the second gathering demons. He is indeed a charmer, but the Torah put this charmer, who gathers demons, among those stoned. -/
namespace Talmud.IncenseToGatherDemons
open Catalog

def paragraph17 : List String := ["אלא", "אמר", "עולא", "במקטר", "לשד"]
def paragraph18 : List String := ["א\"ל", "רבא", "מקטר", "לשד", "עובד", "עבודת", "כוכבים", "הוא", "אלא", "אמר", "רבא", "במקטר", "לחבר"]
def paragraph19 : List String := ["אמר", "ליה", "אביי", "המקטר", "לחבר", "חובר", "חבר", "הוא"]
def paragraph20 : List String := ["אין", "והתורה", "אמרה", "חובר", "זה", "בסקילה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph20
abbrev stoned (idolatry gathers : Bool) := idolatry || gathers

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "עולא"]) else
  if p = «rava» then decide ((words.drop 13).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 18).take 3 = ["אמר", "ליה", "אביי"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["מקטר", "לשד", "עובד", "עבודת", "כוכבים", "הוא"]) ∧
    (stoned true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (i : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 27).take 5 = ["והתורה", "אמרה", "חובר", "זה", "בסקילה"]) ∧
    (stoned i true = true ∧ stoned false false = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IncenseToGatherDemons
