import VerifiedTalmud.Catalog
/-! 29a:19. The flag marks onion leaves. One ruling speaks of leaves, which are harmful and do not serve for an eiruv; the other of bulbs, which do. First flag: he ate onion; second: the leaves. One does not ask why he died, Shmuel says, only when he ate leaves; bulbs pose no danger. -/
namespace Talmud.OnionLeavesAndOnionBulbs
open Catalog

def words : List String := ["לא", "קשיא", "הא", "בעלים", "הא", "באימהות", "דתניא", "אכל", "בצל", "והשכים", "ומת", "אין", "אומרין", "ממה", "מת", "ואמר", "שמואל", "לא", "שנו", "אלא", "בעלים", "אבל", "באימהות", "לית", "לן", "בה", "ובעלין", "נמי", "לא", "אמרן", "אלא"]

abbrev usableForEiruv (leaves : Bool) : Bool := !leaves
abbrev askCause (ateOnion leaves : Bool) : Bool := !(ateOnion && leaves)

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 15).take 2 = ["ואמר", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["הא", "בעלים", "הא", "באימהות"]) ∧
    (usableForEiruv true = false ∧ usableForEiruv false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 4 = ["לא", "שנו", "אלא", "בעלים"]) ∧
    (askCause true true = false ∧ askCause a false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.OnionLeavesAndOnionBulbs
