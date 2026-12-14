import VerifiedTalmud.Catalog
/-! 70a:20–21. He asked about walls of the womb that were thinned; Rabbi Zeira answered with his own question to Rabbi Asi about a breached wall. The first flag marks some standing wall, the second walls that are only thinned; thinned walls raise no dilemma. It arose only where some standing wall remains in the world; for thinned walls there was no question. The Bavli’s רבי אסי is rabbi-assi. -/
namespace Talmud.ThinnedWallsOfTheWomb
open Catalog

def paragraph20 : List String := ["בעי", "מיניה", "ר'", "ירמיה", "מר'", "זירא", "נגממו", "כותלי", "בית", "הרחם", "מהו", "א\"ל", "קא", "נגעת", "בבעיא", "דאיבעיא", "לן", "דבעי", "ר'", "זירא", "ואמרי", "לה", "בעא", "מיניה", "ר'", "זירא", "מרבי", "אסי", "עומד", "מרובה", "על", "הפרוץ", "ויצא", "דרך", "פרוץ", "פרוץ", "מרובה", "על", "העומד", "ויצא", "דרך", "עומד", "מאי"]
def paragraph21 : List String := ["עד", "כאן", "לא", "איבעיא", "ליה", "אלא", "פרוץ", "מרובה", "על", "העומד", "דאיכא", "עומד", "בעולם", "אבל", "נגממו", "לא", "קא", "מיבעיא", "ליה:"]

def words : List String := paragraph20 ++ paragraph21
abbrev dilemmaArises (someStanding thinnedOnly : Bool) : Bool := someStanding && !thinnedOnly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  if p = «rabbi-assi» then decide ((words.drop 26).take 2 = ["מרבי", "אסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 6).take 5 = ["נגממו", "כותלי", "בית", "הרחם", "מהו"]) ∧
    (dilemmaArises s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 53).take 3 = ["דאיכא", "עומד", "בעולם"]) ∧
    (dilemmaArises true false = true ∧ dilemmaArises false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThinnedWallsOfTheWomb
