import VerifiedTalmud.Catalog
/-! 4a:25–26. Rav Zevid answers Rav Mari (the catalog’s only plain Rav Mari is used) that forbidden fat must be common to ox, sheep and goat; the tail is found only in the sheep. The flags mark presence in each species. Rabbi Yishmael (the Tanna Rabbi Yishmael ben Elisha) says the superfluous “goat” separates the species, so one is lashed for each kind eaten; without the separation one is lashed once. -/
namespace Talmud.FatCommonToAllThree
open Catalog

def paragraph25 : List String := ["ואיבעית", "אימא", "היינו", "טעמייהו", "דרבנן", "כדאמר", "ליה", "רב", "מרי", "לרב", "זביד", "אלא", "מעתה", "אליה", "דחולין", "תיתסר", "אמר", "ליה", "עליך", "אמר", "קרא", "(ויקרא", "ז,", "כג)", "כל", "חלב", "שור", "וכשב", "ועז", "דבר", "השוה", "בשלשתן", "בעינן", "וליכא"]
def paragraph26 : List String := ["הלכך", "כי", "אתא", "שור", "וכשב", "ועז", "למישרי", "אליה", "דחולין", "הוא", "דאתא", "ור'", "ישמעאל", "אמר", "לך", "א\"כ", "לימא", "קרא", "כל", "חלב", "שור", "וכשב", "עז", "למה", "לי", "ש\"מ", "לחלק"]

def words : List String := paragraph25 ++ paragraph26
abbrev forbiddenFat (ox sheep goat : Bool) : Bool := ox && sheep && goat
abbrev lashes (separated : Bool) (kinds : Nat) : Nat := if separated then kinds else 1
abbrev asker : Person := «rav-mari-b-rachel»
abbrev answerer : Person := «rav-zevid»
abbrev separator : Person := «rabbi-yishmael-b-elisha»

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 7).take 2 = ["רב", "מרי"]) else
  if p = «rav-zevid» then decide ((words.drop 9).take 2 = ["לרב", "זביד"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 46).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 29).take 5 = ["דבר", "השוה", "בשלשתן", "בעינן", "וליכא"]) ∧
    (asker = «rav-mari-b-rachel» ∧ answerer = «rav-zevid» ∧ forbiddenFat false true false = false ∧ forbiddenFat true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mari-b-rachel» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 56).take 3 = ["עז", "למה", "לי"]) ∧
    (separator = «rabbi-yishmael-b-elisha» ∧ lashes true 3 = 3 ∧ lashes false 3 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatCommonToAllThree
