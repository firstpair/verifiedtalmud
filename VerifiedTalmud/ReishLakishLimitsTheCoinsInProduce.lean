import VerifiedTalmud.Catalog
/-! 26b:14. The first flag says the produce was bought or received from another, the second that the coins were bundled. Loose coins belong to the finder; bundled coins carry a mark and must be proclaimed. The paragraph opens the limitation that follows. The function gives the authority in whose name a speaker reports: Reish Lakish reports in the name of Rabbi Yannai, and Rabbi Yannai is not said here to report from anyone. -/
namespace Talmud.ReishLakishLimitsTheCoinsInProduce
open Catalog

def words : List String := ["הלוקח", "פירות", "מחבירו", "וכו':", "אמר", "ריש", "לקיש", "משום", "רבי", "ינאי", "לא", "שנו", "אלא"]

abbrev buyerKeeps (received bundled : Bool) : Bool := received && !bundled
abbrev reportedFrom (p : Person) : Option Person := if p = «rabbi-shimon-b-lakish» then some «rabbi-yannai» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yannai» then decide ((words.drop 8).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 3 = ["הלוקח", "פירות", "מחבירו"]) ∧
    (buyerKeeps true b = !b ∧ buyerKeeps false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 9 = ["אמר", "ריש", "לקיש", "משום", "רבי", "ינאי", "לא", "שנו", "אלא"]) ∧
    (reportedFrom «rabbi-shimon-b-lakish» = some «rabbi-yannai» ∧ reportedFrom «rabbi-yannai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReishLakishLimitsTheCoinsInProduce
