import VerifiedTalmud.Catalog
/-! 10b:16–18. The first flag selects Rav’s view, shared by Rabbi Shimon ben Lakish, the second a pregnant or nursing woman. Rav applies the limit to all four cases of the Mishnah. Shmuel, and Rabbi Yoḥanan with him, limit it to the virgin and the old woman; a pregnant or nursing woman’s time suffices throughout. -/
namespace Talmud.HerTimeSufficesForPregnantAndNursing
open Catalog

def paragraph16 : List String := ["במה", "אמרו", "דיה", "שעתה", "וכו'", "אמר", "רב", "אכולהו"]
def paragraph17 : List String := ["ושמואל", "אמר", "ל\"ש", "אלא", "בתולה", "וזקנה", "אבל", "מעוברת", "ומניקה", "דיין", "כל", "ימי", "עיבורן", "דיין", "כל", "ימי", "מניקותן"]
def paragraph18 : List String := ["וכן", "אמר", "ר'", "שמעון", "בן", "לקיש", "אכולהו", "ורבי", "יוחנן", "אמר", "לא", "שנו", "אלא", "בתולה", "וזקנה", "אבל", "מעוברת", "ומניקה", "דיין", "כל", "ימי", "עיבורן", "דיין", "כל", "ימי", "מניקותן", "כתנאי", "מעוברת", "ומניקה", "שהיו"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev onlyFirstSighting (ravView pregnantOrNursing : Bool) := ravView || !pregnantOrNursing

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 6).take 1 = ["רב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 8).take 1 = ["ושמואל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 28).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 2 = ["ורבי", "יוחנן"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 8 = ["במה", "אמרו", "דיה", "שעתה", "וכו'", "אמר", "רב", "אכולהו"]) ∧
    (onlyFirstSighting true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 7 = ["אבל", "מעוברת", "ומניקה", "דיין", "כל", "ימי", "עיבורן"]) ∧
    (onlyFirstSighting false p = !p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.HerTimeSufficesForPregnantAndNursing
