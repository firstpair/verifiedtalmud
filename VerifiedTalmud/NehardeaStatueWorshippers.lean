import VerifiedTalmud.Catalog
/-! 24b:11. List the names in the order of the paragraph. A true flag denotes a public place where many are present. -/
namespace Talmud.NehardeaStatueWorshippers
open Catalog

def words : List String := ["ומי", "חיישינן", "לחשדא", "והא", "ההיא", "בי", "כנישתא", "דשף", "ויתיב", "בנהרדעא", "דהוה", "ביה", "אנדרטא", "והוו", "עיילי", "רב", "ושמואל", "ואבוה", "דשמואל", "ולוי", "ומצלו", "התם", "ולא", "חיישי", "לחשדא", "רבים", "שאני"]

abbrev worshippers : List Person := [«rav», «shmuel-(amora)», «avuha-di-shmuel», «levi-b-sisi»]
abbrev suspected (many : Bool) := !many

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 14).take 2 = ["עיילי", "רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 16).take 1 = ["ושמואל"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 17).take 2 = ["ואבוה", "דשמואל"]) else
  if p = «levi-b-sisi» then decide ((words.drop 19).take 1 = ["ולוי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 15).take 5 = ["רב", "ושמואל", "ואבוה", "דשמואל", "ולוי"]) ∧
    (worshippers.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 22).take 5 = ["ולא", "חיישי", "לחשדא", "רבים", "שאני"]) ∧
    (suspected m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.NehardeaStatueWorshippers
