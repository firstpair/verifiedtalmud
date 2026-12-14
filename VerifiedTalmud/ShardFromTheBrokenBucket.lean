import VerifiedTalmud.Catalog
/-! 18a:4–5. The flag marks direct damage, the number its cost. Full cost for the first vessel, half for the one hit by the shard. The flags mark damage by a force of a force and the answer that it equals the animal’s own force. Only if it does not would Sumakhos award half for the shard. -/
namespace Talmud.ShardFromTheBrokenBucket
open Catalog

def paragraph4 : List String := ["אי", "סומכוס", "אימא", "סיפא", "ניתז", "ממנו", "שבר", "ונפל", "על", "כלי", "אחר", "ושברה", "על", "הראשון", "משלם", "נזק", "שלם", "ועל", "האחרון", "משלם", "חצי", "נזק", "ואי", "סומכוס", "מי", "אית", "ליה", "חצי", "נזק"]
def paragraph5 : List String := ["וכי", "תימא", "שאני", "ליה", "לסומכוס", "בין", "נזק", "כחו", "לכח", "כחו", "ואלא", "הא", "דבעי", "רב", "אשי", "כח", "כחו", "לסומכוס", "ככחו", "דמי", "או", "לאו", "ככחו", "דמי"]

def words : List String := paragraph4 ++ paragraph5
abbrev payment (direct : Bool) (damage : Nat) : Nat := if direct then damage else damage / 2
abbrev sumkhosFull (secondary likePrimary : Bool) : Bool := !secondary || likePrimary

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 1).take 1 = ["סומכוס"]) else
  if p = «rav-ashi» then decide ((words.drop 42).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 10 = ["על", "הראשון", "משלם", "נזק", "שלם", "ועל", "האחרון", "משלם", "חצי", "נזק"]) ∧
    (payment true 100 = 100 ∧ payment false 100 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 44).take 9 = ["כח", "כחו", "לסומכוס", "ככחו", "דמי", "או", "לאו", "ככחו", "דמי"]) ∧
    (sumkhosFull false l = true ∧ sumkhosFull true false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShardFromTheBrokenBucket
