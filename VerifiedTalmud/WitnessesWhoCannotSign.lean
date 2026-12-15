import VerifiedTalmud.Catalog
/-! 19a:12–13. Rav: cut a stencil of their names into blank paper and fill the cuts with ink (method 1); Shmuel: write the names for them with lead (method 2). Rabbi Ḥiyya speaks of lead itself, which is permanent writing; Shmuel of lead water, which only marks the letters for tracing. Flags: lead itself; lead water. -/
namespace Talmud.WitnessesWhoCannotSign
open Catalog

def paragraph12 : List String := ["איתמר", "עדים", "שאין", "יודעים", "לחתום", "רב", "אמר", "מקרעין", "להם", "נייר", "חלק", "וממלאים", "את", "הקרעים", "דיו", "ושמואל", "אמר", "באבר"]
def paragraph13 : List String := ["באבר", "סלקא", "דעתך", "והתני", "רבי", "חייא", "כתבו", "באבר", "בשחור", "ובשיחור", "כשר", "לא", "קשיא", "הא", "באברא", "הא", "במיא", "דאברא"]

def words : List String := paragraph12 ++ paragraph13
abbrev method (p : Person) : Nat := if p = «rav» then 1 else if p = «shmuel-(amora)» then 2 else 0
abbrev permanent (lead leadWater : Bool) : Bool := lead && !leadWater

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 2 = ["רב", "אמר"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["ושמואל", "אמר"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 21).take 3 = ["והתני", "רבי", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 7).take 8 = ["מקרעין", "להם", "נייר", "חלק", "וממלאים", "את", "הקרעים", "דיו"]) ∧
    (method «rav» = 1 ∧ method «shmuel-(amora)» = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 31).take 5 = ["הא", "באברא", "הא", "במיא", "דאברא"]) ∧
    (permanent true false = true ∧ permanent false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessesWhoCannotSign
