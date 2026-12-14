import VerifiedTalmud.Catalog
/-! 65b:14–15. The baraita describes one who starves himself and lodges in a cemetery so that a spirit of impurity rests on him, and it does. The first flag is starving himself; the second that he seeks purity; the third that sins separate him from God. If a spirit of impurity comes to one who starves for it, a spirit of purity should come all the more to one who starves for that; only our sins prevent it. -/
namespace Talmud.StarvingForASpiritOfPurity
open Catalog

def paragraph14 : List String := ["דורש", "למתים", "כדתניא", "(דברים", "יח,", "יא)", "ודורש", "אל", "המתים", "זה", "המרעיב", "עצמו", "והולך", "ולן", "בבה\"ק", "כדי", "שתשרה", "עליו", "רוח", "טומאה"]
def paragraph15 : List String := ["וכשהיה", "ר\"ע", "מגיע", "למקרא", "זה", "היה", "בוכה", "ומה", "המרעיב", "עצמו", "כדי", "שתשרה", "עליו", "רוח", "טומאה", "שורה", "עליו", "רוח", "טומאה", "המרעיב", "עצמו", "כדי", "שתשרה", "עליו", "רוח", "טהרה", "על", "אחת", "כמה", "וכמה", "אבל", "מה", "אעשה", "שעונותינו", "גרמו", "לנו", "שנאמר", "(ישעיהו", "נט,", "ב)", "כי", "[אם]", "עונותיכם", "היו", "מבדילים", "ביניכם", "לבין", "אלהיכם"]

def words : List String := paragraph14 ++ paragraph15
abbrev settles (starves forPurity sinsBlock : Bool) := starves && !(forPurity && sinsBlock)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 21).take 2 = ["ר\"ע", "מגיע"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 9).take 5 = ["זה", "המרעיב", "עצמו", "והולך", "ולן"]) ∧
    (settles true false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 53).take 3 = ["שעונותינו", "גרמו", "לנו"]) ∧
    (settles true true b = !b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StarvingForASpiritOfPurity
