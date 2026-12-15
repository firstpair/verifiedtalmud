import VerifiedTalmud.Catalog
/-! 19a:13–14. The first flag marks sand (as against the listed residue, manure, salt and rocks), the second that it is damp. Rava says dry sand heats what is hot and cools what is cold and does no damage to the wall. Rabbi Oshaya’s baraita speaks of damp sand, which damages the wall with its moisture; our mishna covers moisture with the water channel. -/
namespace Talmud.DampSandFromTheWall
open Catalog

def paragraph13 : List String := ["אלא", "אמר", "רבא", "התם", "היינו", "טעמא", "דלא", "קתני", "סלעים", "משום", "דמשתכי", "לה", "לקדרה", "הכא", "היינו", "טעמא", "דלא", "קתני", "חול", "משום", "דמחמימי", "חיים", "ומקרירי", "קריר"]
def paragraph14 : List String := ["והא", "תני", "רבי", "אושעיא", "חול", "התם", "במתונא", "תנא", "דידן", "נמי", "ליתני", "ולוקמיה", "במתונא", "הא", "תנא", "ליה", "אמת", "המים"]

def words : List String := paragraph13 ++ paragraph14
abbrev damagesWall (sand damp : Bool) : Bool := !sand || damp

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 24).take 4 = ["והא", "תני", "רבי", "אושעיא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 19).take 5 = ["משום", "דמחמימי", "חיים", "ומקרירי", "קריר"]) ∧
    (damagesWall true false = false ∧ damagesWall false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 29).take 2 = ["התם", "במתונא"]) ∧
    (damagesWall true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DampSandFromTheWall
