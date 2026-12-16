import VerifiedTalmud.Catalog
/-! 36a:4. The question repeats the rationale for public benefit, with the clause boundary marked on the first occurrence. It asks whether the requirement already has scriptural force. Jeremiah’s citation puts writing and sealing together. Whether this governs the precise requirement in the mishnah remains to be resolved. -/
namespace Talmud.TheSigningEnactmentAndJeremiahsVerse
open Catalog

def words : List String := ["והעדים", "חותמין", "על", "הגט", "מפני", "תיקון", "העולם:", "מפני", "תיקון", "העולם", "דאורייתא", "הוא", "דכתיב", "(ירמיהו", "לב,", "מד)", "וכתוב", "בספר", "וחתום"]

abbrev purpose154 := (words.drop 4).take 3
abbrev challenge154 := (words.drop 7).take 3

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 13).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 7 = ["והעדים", "חותמין", "על", "הגט", "מפני", "תיקון", "העולם:"] ∧
     (words.drop 7).take 5 = ["מפני", "תיקון", "העולם", "דאורייתא", "הוא"]) ∧
    (purpose154.take 2 = challenge154.take 2 ∧ purpose154.drop 2 = ["העולם:"] ∧ challenge154.drop 2 = ["העולם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «jeremiah» = true ∧
     (words.drop 16).take 3 = ["וכתוב", "בספר", "וחתום"]) ∧
    (words.drop 16 = ["וכתוב","בספר","וחתום"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSigningEnactmentAndJeremiahsVerse
