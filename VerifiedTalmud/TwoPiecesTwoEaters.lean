import VerifiedTalmud.Catalog
/-! 22b:25–26. The flags mark that he ate the first and the second piece; the value is 0 for nothing, 1 for a provisional guilt offering (Rabbi Akiva’s view for one piece) and 2 for a definite guilt offering. Eating both makes the misuse certain. The flag marks Rabbi Shimon’s view that the two together bring one definite guilt offering; otherwise, on Rabbi Akiva’s view, each eater brings his own provisional offering. ר"ש and ר"ע of this mishna are taken as Rabbi Shimon bar Yochai and Rabbi Akiva; Rabbi Yose is the Tanna Yose b. Halafta, whose view continues past the cited words. -/
namespace Talmud.TwoPiecesTwoEaters
open Catalog

def paragraph25 : List String := ["חתיכה", "של", "חולין", "וחתיכה", "של", "הקדש", "אכל", "אחת", "מהן", "ואין", "יודע", "איזה", "מהן", "אכל", "פטור", "ר\"ע", "מחייב", "אשם", "תלוי", "אכל", "את", "השניה", "מביא", "אשם", "ודאי"]
def paragraph26 : List String := ["אכל", "אחד", "את", "הראשונה", "ובא", "אחר", "ואכל", "את", "השניה", "זה", "מביא", "אשם", "תלוי", "וזה", "מביא", "אשם", "תלוי", "דברי", "ר\"ע", "ר\"ש", "אומר", "שניהן", "מביאין", "אשם", "אחד", "ר'", "יוסי", "אומר"]

def words : List String := paragraph25 ++ paragraph26
abbrev guilt (ateFirst ateSecond : Bool) : Nat := if ateFirst && ateSecond then 2 else if ateFirst || ateSecond then 1 else 0
abbrev offerings (eaters : Nat) (jointDefinite : Bool) : Nat := if jointDefinite then 1 else eaters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 3 = ["ר\"ע", "מחייב", "אשם"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 44).take 3 = ["ר\"ש", "אומר", "שניהן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 50).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 6 = ["אכל", "את", "השניה", "מביא", "אשם", "ודאי"]) ∧
    (guilt true true = 2 ∧ (guilt f s = 1 ↔ f ≠ s)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 8 = ["זה", "מביא", "אשם", "תלוי", "וזה", "מביא", "אשם", "תלוי"]) ∧
    (offerings 2 j = 1 ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.TwoPiecesTwoEaters
