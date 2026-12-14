import VerifiedTalmud.Catalog
/-! 62a:15. Count two horizontal motions and two vertical ones as the wording lists them. Assume the four motions are divided between the two purposes with two for the winds. -/
namespace Talmud.WavingFourMotions
open Catalog

def words : List String := ["במערבא", "מתנו", "הכי", "אמר", "רב", "חמא", "בר", "עוקבא", "אמר", "רבי", "יוסי", "בר", "רבי", "חנינא", "מוליך", "ומביא", "כדי", "לעצור", "רוחות", "רעות", "מעלה", "ומוריד", "כדי", "לעצור", "טללים", "רעים"]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hamai-b-uqba» then decide ((words.drop 5).take 3 = ["חמא", "בר", "עוקבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 4 = ["יוסי", "בר", "רבי", "חנינא"]) else
  false

theorem textualCase (h v : Nat) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 14).take 12 = ["מוליך", "ומביא", "כדי", "לעצור", "רוחות", "רעות", "מעלה", "ומוריד", "כדי", "לעצור", "טללים", "רעים"]) ∧
    (h = 2 → v = 2 → h + v = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h v : Nat) :
    (inPassage «rebbi-hamai-b-uqba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 20).take 6 = ["מעלה", "ומוריד", "כדי", "לעצור", "טללים", "רעים"]) ∧
    (h + v = 4 → h = 2 → v = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WavingFourMotions
