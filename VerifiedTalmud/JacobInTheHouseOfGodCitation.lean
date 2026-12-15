import VerifiedTalmud.Catalog
/-! 88a:3. Compare the construct phrase in the citation and in the question. Distinguish the two names after the contrast from the name in the quoted phrase. Retain the conjunction on Isaac. -/
namespace Talmud.JacobInTheHouseOfGodCitation
open Catalog

def words : List String := ["ואמר", "ר'", "אלעזר", "מאי", "דכתיב", "(ישעיהו", "ב,", "ג)", "והלכו", "עמים", "רבים", "ואמרו", "לכו", "ונעלה", "אל", "הר", "ה'", "אל", "בית", "אלהי", "יעקב", "וגו'", "אלהי", "יעקב", "ולא", "אלהי", "אברהם", "ויצחק"]

abbrev housePhrase := (words.drop 19).take 2
abbrev repeated := (words.drop 22).take 2
abbrev contrasted := words.drop 26

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 2 = ["ר'", "אלעזר"]) else
  if p = «jacob» then decide ((words.drop 20).take 1 = ["יעקב"]) else
  if p = «abraham» then decide ((words.drop 26).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 27).take 1 = ["ויצחק"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «jacob» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 0).take 3 = ["ואמר", "ר'", "אלעזר"] ∧
     (words.drop 17).take 4 = ["אל", "בית", "אלהי", "יעקב"] ∧
     (words.drop 22).take 3 = ["אלהי", "יעקב", "ולא"]) ∧
    (housePhrase = ["אלהי","יעקב"] ∧ repeated = housePhrase) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «jacob» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 25).take 3 = ["אלהי", "אברהם", "ויצחק"]) ∧
    (contrasted = ["אברהם","ויצחק"] ∧ "יעקב" ∉ contrasted) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JacobInTheHouseOfGodCitation
