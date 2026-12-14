import VerifiedTalmud.Catalog
/-! 19b:3. The first flag selects Rabbi Yehuda’s view, the second marks a suitor who is himself a king. The Sages reply to that view in the baraita. They read it of the women of Saul’s house who were fit for David, his daughters, not his widows. -/
namespace Talmud.WomenFitFromTheKingsHouse
open Catalog

def words : List String := ["ואין", "נושאין", "כו':", "תניא", "אמרו", "לו", "לר'", "יהודה", "נשים", "הראויות", "לו", "מבית", "המלך", "ומאי", "נינהו", "מירב", "ומיכל"]

abbrev widowPermitted (yehuda suitorIsKing : Bool) := yehuda && suitorIsKing
abbrev fitForDavid : List Person := [«merab», «mikhal»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["יהודה", "נשים"]) else
  if p = «merab» then decide ((words.drop 15).take 1 = ["מירב"]) else
  if p = «mikhal» then decide ((words.drop 16).take 1 = ["ומיכל"]) else
  false

theorem textualCase (y k : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «merab» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 3).take 3 = ["תניא", "אמרו", "לו"]) ∧
    (widowPermitted y k = true ↔ (y = true ∧ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «merab» = true ∧
     inPassage «mikhal» = true ∧
     (words.drop 8).take 9 = ["נשים", "הראויות", "לו", "מבית", "המלך", "ומאי", "נינהו", "מירב", "ומיכל"]) ∧
    (fitForDavid.length = 2 ∧ fitForDavid = [«merab», «mikhal»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenFitFromTheKingsHouse
