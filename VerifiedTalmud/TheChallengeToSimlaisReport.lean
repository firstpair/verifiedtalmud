import VerifiedTalmud.Catalog
/-! 36a:5. The aligned exchange identifies Rabbi Simlai of Lod as the source under challenge. The local generalization belongs to Rav’s argument. The translation resolves the alternating speakers as Shmuel and Rav. The passage records an offer without reporting that Simlai came. -/
namespace Talmud.TheChallengeToSimlaisReport
open Catalog

def words : List String := ["א\"ל", "שמלאי", "לודאה", "קא", "אמרת", "שאני", "לודאי", "דמזלזלו", "א\"ל", "אשלח", "ליה", "איכסיף"]

abbrev responses521 := [(«rav»,"challenge"),(«shmuel-(amora)»,"offer to summon"),(«rav»,"embarrassment")]

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 1 = ["א\"ל"]) else
  if p = «rabbi-simlai» then decide ((words.drop 1).take 2 = ["שמלאי", "לודאה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["א\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 7 = ["שמלאי", "לודאה", "קא", "אמרת", "שאני", "לודאי", "דמזלזלו"]) ∧
    (responses521.head? = some («rav»,"challenge") ∧ «rabbi-simlai» ≠ «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-simlai» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 4 = ["א\"ל", "אשלח", "ליה", "איכסיף"]) ∧
    (responses521.tail = [(«shmuel-(amora)»,"offer to summon"),(«rav»,"embarrassment")]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheChallengeToSimlaisReport
