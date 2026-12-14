import VerifiedTalmud.Catalog
/-! 49b:5. The flags record being a student of Rabbi Meir and forcing one’s way in. Sumkhos pushed in after Rabbi Meir’s death. -/
namespace Talmud.SumkhosForcesEntry
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "אחר", "פטירתו", "של", "רבי", "מאיר", "אמר", "להן", "רבי", "יהודה", "לתלמידיו", "אל", "יכנסו", "תלמידי", "רבי", "מאיר", "לכאן", "מפני", "שקנתרנין", "הן", "ולא", "ללמוד", "תורה", "הן", "באין", "אלא", "לקפחני", "בהלכות", "הן", "באין", "דחק", "סומכוס", "ונכנס"]

abbrev entered (meirStudent forced : Bool) := !meirStudent || forced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["מאיר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["רבי", "יהודה", "לתלמידיו"]) else
  if p = «sumkhos» then decide ((words.drop 33).take 1 = ["סומכוס"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 13).take 6 = ["אל", "יכנסו", "תלמידי", "רבי", "מאיר", "לכאן"]) ∧
    (entered true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 32).take 3 = ["דחק", "סומכוס", "ונכנס"]) ∧
    (entered m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.SumkhosForcesEntry
