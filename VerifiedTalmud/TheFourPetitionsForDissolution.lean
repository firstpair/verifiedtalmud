import VerifiedTalmud.Catalog
/-! 21b:8. The next paragraph identifies Rabbi Asi with regret and Rabbi Elazar with a vow prompted by anger. Rabbi Yoḥanan raises the neighbors’ response and Rabbi Yannai the Elder asks about the heavenly record on 22a. The four speakers are distinct. -/
namespace Talmud.TheFourPetitionsForDissolution
open Catalog

def words : List String := ["(סימן", "אסי", "ואלעזר", "יוחנן", "וינאי)"]

abbrev judges747 : List Person := [«rabbi-assi», «rabbi-elazar-b-pedat», «rabbi-yochanan-b-napacha», «rabbi-yannai»]
abbrev cases747 := judges747.zip ["regret", "anger", "neighbors", "heavenly record"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 1).take 1 = ["אסי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["ואלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 4).take 1 = ["וינאי)"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 3 = ["(סימן", "אסי", "ואלעזר"]) ∧
    (cases747.take 2 = [(«rabbi-assi», "regret"), («rabbi-elazar-b-pedat», "anger")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 3).take 2 = ["יוחנן", "וינאי)"]) ∧
    (cases747.drop 2 = [(«rabbi-yochanan-b-napacha», "neighbors"), («rabbi-yannai», "heavenly record")] ∧ judges747.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourPetitionsForDissolution
