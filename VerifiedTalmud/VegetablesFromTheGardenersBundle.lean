import VerifiedTalmud.Catalog
/-! 105b:13. The first flag says the reason is the appearance of gluttony, the second that it is danger from sorcery. Abaye first thought it looked gluttonous. It is harmful because of sorcery; on either reason one does not eat from the bundle. The master is left unnamed. -/
namespace Talmud.VegetablesFromTheGardenersBundle
open Catalog

def words : List String := ["ואמר", "אביי", "מריש", "הוה", "אמינא", "האי", "דלא", "אכלי", "ירקא", "מכישא", "דאסר", "גינאה", "משום", "דמיחזי", "כרעבתנותא", "אמר", "לי", "מר", "משום", "דקשי", "לכשפים"]

abbrev eatFromBundle (gluttonyReason sorceryReason : Bool) : Bool := !(gluttonyReason || sorceryReason)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 13 = ["מריש", "הוה", "אמינא", "האי", "דלא", "אכלי", "ירקא", "מכישא", "דאסר", "גינאה", "משום", "דמיחזי", "כרעבתנותא"]) ∧
    (eatFromBundle true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 15).take 6 = ["אמר", "לי", "מר", "משום", "דקשי", "לכשפים"]) ∧
    (eatFromBundle g true = false ∧ eatFromBundle false false = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.VegetablesFromTheGardenersBundle
