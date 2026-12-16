import VerifiedTalmud.Catalog
/-! 58b:20. Ze’eiri transmits Rabbi Ḥanina’s description of the person who threatens another. The first citation is I Samuel 2:16. The very next verse supplies the judgment about the youths that the argument applies to a threat. -/
namespace Talmud.TheThreatAndTheNextVerse
open Catalog

def words : List String := ["(אמר)", "זעירי", "א\"ר", "חנינא", "נקרא", "חוטא", "שנאמר", "(שמואל", "א", "ב,", "טז)", "ואם", "לא", "לקחתי", "בחזקה", "וכתיב", "(שמואל", "א", "ב,", "יז)", "ותהי", "חטאת", "הנערים", "גדולה", "מאד"]

abbrev citations106 := ((words.drop 7).take 4, (words.drop 16).take 4)

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 1).take 1 = ["זעירי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase  :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 4).take 2 = ["נקרא", "חוטא"] ∧
     (words.drop 11).take 4 = ["ואם", "לא", "לקחתי", "בחזקה"]) ∧
    (citations106.1 = ["(שמואל", "א", "ב,", "טז)"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 15).take 10 = ["וכתיב", "(שמואל", "א", "ב,", "יז)", "ותהי", "חטאת", "הנערים", "גדולה", "מאד"]) ∧
    (citations106.2 = ["(שמואל", "א", "ב,", "יז)"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreatAndTheNextVerse
