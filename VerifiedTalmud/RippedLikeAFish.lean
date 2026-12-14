import VerifiedTalmud.Catalog
/-! 21a:8. Rabbi Shmuel bar Nahmani in Rabbi Yohanan’s name. The first flag marks the ripping, the second convulsing. Rabbi Shmuel bar Yitzhak adds “and from his back”, read here as making the side irrelevant: either ripping makes him a corpse. The flag marks convulsing. -/
namespace Talmud.RippedLikeAFish
open Catalog

def words : List String := ["אמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "קרעו", "כדג", "מטמא", "באהל", "א\"ר", "שמואל", "בר", "יצחק", "ומגבו"]

abbrev deadForImpurity (ripped convulsing : Bool) := ripped || !convulsing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 2).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 12).take 3 = ["שמואל", "בר", "יצחק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 7).take 4 = ["קרעו", "כדג", "מטמא", "באהל"]) ∧
    (deadForImpurity true c = true ∧ deadForImpurity false true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 15).take 1 = ["ומגבו"]) ∧
    (deadForImpurity true c = true ∧ deadForImpurity false c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.RippedLikeAFish
