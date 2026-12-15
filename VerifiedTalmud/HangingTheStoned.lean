import VerifiedTalmud.Catalog
/-! 46a:13. The appointee places the dead man’s two hands one upon the other and hangs him by them: one hand and the other, two. The first flag marks Rabbi Yosei’s view, the second hanging the way butchers do; for the first Tanna the post is sunk into the ground, while Rabbi Yosei leans it against a wall and hangs the corpse like a butcher. -/
namespace Talmud.HangingTheStoned
open Catalog

def words : List String := ["מתני׳", "כיצד", "תולין", "אותו", "משקעין", "את", "הקורה", "בארץ", "והעץ", "יוצא", "ומקיף", "שתי", "ידיו", "זו", "על", "גב", "זו", "ותולה", "אותו", "רבי", "יוסי", "אומר", "הקורה", "מוטה", "על", "הכותל", "ותולה", "אותו", "כדרך", "שהטבחין", "עושין"]

abbrev handsBound (left right : Nat) := left + right
abbrev postSunk (followsYosei : Bool) (butcherStyle : Bool) := !followsYosei && !butcherStyle

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 3 = ["רבי", "יוסי", "אומר"]) else
  false

theorem textualCase (l r : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 7 = ["ומקיף", "שתי", "ידיו", "זו", "על", "גב", "זו"]) ∧
    (l = 1 → r = 1 → handsBound l r = 2) := by
  refine ⟨by decide, ?_⟩
  unfold handsBound
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 4 = ["הקורה", "מוטה", "על", "הכותל"]) ∧
    (postSunk true b = false ∧ postSunk false false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.HangingTheStoned
