import VerifiedTalmud.Catalog
/-! 13a:3–4. The first flag marks a binding made by Heaven, which the ruling does not treat as a bundle. Rav Ḥisda reports the same two rules for reed stalks in the name of Ravina bar Sheila, who is not linked. The second flag marks a tie at one end only. -/
namespace Talmud.NaturalBundlesForRoofing
open Catalog

def paragraph3 : List String := ["אמר", "רב", "גידל", "אמר", "רב", "האי", "אפקותא", "דדיקלא", "מסככין", "בהו", "אע\"ג", "דאגידי", "אגד", "בידי", "שמים", "לא", "שמיה", "אגד", "אע\"ג", "דהדר", "אגיד", "להו", "איגד", "בחד", "לא", "שמיה", "אגד"]
def paragraph4 : List String := ["אמר", "רב", "חסדא", "אמר", "רבינא", "בר", "שילא", "הני", "דוקרי", "דקני", "מסככין", "בהו", "אע\"ג", "דאגידי", "נינהו", "אגד", "בידי", "שמים", "לא", "שמיה", "אגד", "אע\"ג", "דהדר", "אגיד", "להו", "איגד", "בחד", "לא", "שמיה", "אגד"]

def words : List String := paragraph3 ++ paragraph4
abbrev countsAsBundle (boundByNature tiedSingly : Bool) := !boundByNature && !tiedSingly

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 1).take 2 = ["רב", "גידל"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["אמר", "רב", "האי"]) else
  if p = «rav-chisda» then decide ((words.drop 28).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 5 = ["האי", "אפקותא", "דדיקלא", "מסככין", "בהו"]) ∧
    (countsAsBundle true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 34).take 5 = ["הני", "דוקרי", "דקני", "מסככין", "בהו"]) ∧
    (countsAsBundle n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NaturalBundlesForRoofing
