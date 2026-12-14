import VerifiedTalmud.Catalog
/-! 80a:1–2. Fruit designated for the idolatrous rite; the second flag marks tasting it. Dates set aside for beer drunk on their festival; other fruit is not forbidden. In the text “Amemar said” is bracketed. -/
namespace Talmud.DatesForTheFestivalBeer
open Catalog

def paragraph1 : List String := ["ואין", "טועמין", "מפירותיה"]
def paragraph2 : List String := ["ושמואל", "אמר", "כגון", "דאמרי", "הני", "תמרי", "לשיכרא", "דבי", "נצרפי", "דשתו", "ליה", "ביום", "חגם", "(אמר", "אמימר)", "ואמרו", "לי", "סבי", "דפומבדיתא", "הלכתא", "כוותיה", "דשמואל"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbiddenFruit (designatedForWorship tasted : Bool) := designatedForWorship && tasted

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 2 = ["ושמואל", "אמר"]) else
  if p = «amemar» then decide ((words.drop 16).take 2 = ["(אמר", "אמימר)"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 0).take 3 = ["ואין", "טועמין", "מפירותיה"]) ∧
    (forbiddenFruit true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 7).take 3 = ["הני", "תמרי", "לשיכרא"]) ∧
    (forbiddenFruit false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.DatesForTheFestivalBeer
