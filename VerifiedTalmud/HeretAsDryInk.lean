import VerifiedTalmud.Catalog
/-! 20a:4–5. The first flag marks ink, the second dry ink. Ḥeret is ink, so nothing else serves as the standard of black. Rabbi Ami broke up a lump of dried ink to examine blood with it, so the standard is dry ink. -/
namespace Talmud.HeretAsDryInk
open Catalog

def paragraph4 : List String := ["שחור", "כחרת", "אמר", "רבה", "בר", "רב", "הונא", "חרת", "שאמרו", "דיו", "תניא", "נמי", "הכי", "שחור", "כחרת", "ושחור", "שאמרו", "דיו", "ולימא", "דיו", "אי", "אמר", "דיו", "הוה", "אמינא", "כי", "פכחותא", "דדיותא", "קמ\"ל", "כי", "חרותא", "דדיותא"]
def paragraph5 : List String := ["איבעיא", "להו", "בלחה", "או", "ביבשתא", "תא", "שמע", "דרבי", "אמי", "פלי", "קורטא", "דדיותא", "ובדיק", "בה"]

def words : List String := paragraph4 ++ paragraph5
abbrev blackStandard (ink dry : Bool) : Bool := ink && dry

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 3).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 39).take 2 = ["דרבי", "אמי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 7).take 3 = ["חרת", "שאמרו", "דיו"]) ∧
    (blackStandard false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 41).take 5 = ["פלי", "קורטא", "דדיותא", "ובדיק", "בה"]) ∧
    (blackStandard true true = true ∧ blackStandard true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeretAsDryInk
