import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 24a:6–7. The first flag marks an intention to attach the stone again. The second carries the undecided premise that such a stone counts as attached. In the first version the stone is loose and the priest stands on it. In Rabba Zuti’s version it is uprooted and he stands in its place. -/
namespace Talmud.LooseOrUprootedStone
open Catalog

def paragraph6 : List String := ["בעי", "רבי", "אמי", "נדלדלה", "האבן", "ועמד", "עליה", "מהו", "היכא", "דאין", "דעתו", "לחברה", "לא", "תיבעי", "לך", "דודאי", "חייצא", "כי", "תיבעי", "לך", "דדעתו", "לחברה", "מאי", "כיון", "דדעתו", "לחברה", "כמה", "דמחבר'", "דמיא", "או", "דילמא", "השתא", "מיהא", "הא", "תלישא"]
def paragraph7 : List String := ["רבה", "זוטי", "בעי", "לה", "הכי", "בעי", "רבי", "אמי", "נעקרה", "האבן", "ועמד", "במקומה", "מהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev interposes (intendsToAttach countsAsAttached : Bool) := !intendsToAttach || !countsAsAttached
abbrev asked (stoneLoose stoneUprooted standsOnStone : Bool) := (stoneLoose && standsOnStone) || (stoneUprooted && !standsOnStone)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 4 = ["בעי", "רבי", "אמי", "נדלדלה"]) else
  if p = «rabbah-zuti» then decide ((words.drop 35).take 3 = ["רבה", "זוטי", "בעי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbah-zuti» = true ∧
     (words.drop 15).take 2 = ["דודאי", "חייצא"]) ∧
    (interposes false c = true ∧ (interposes true c = true ↔ c = false)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbah-zuti» = true ∧
     (words.drop 43).take 5 = ["נעקרה", "האבן", "ועמד", "במקומה", "מהו"]) ∧
    ((asked true false s = true ↔ s = true) ∧ (asked false true s = true ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LooseOrUprootedStone
