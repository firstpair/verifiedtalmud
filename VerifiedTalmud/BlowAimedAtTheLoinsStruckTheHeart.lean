import VerifiedTalmud.Catalog
/-! 79a:3–4. The flags mark a blow lethal where aimed, the intended victim being struck, and Rabbi Shimon’s view (the Tanna, taken as Rabbi Shimon bar Yoḥai). The first tanna holds him liable whenever the blow was lethal where aimed. Rabbi Shimon exempts one who meant to kill one person and killed another. -/
namespace Talmud.BlowAimedAtTheLoinsStruckTheHeart
open Catalog

def paragraph3 : List String := ["אבל", "נתכוון", "להכות", "על", "מתניו", "והיה", "בה", "כדי", "להמית", "על", "מתניו", "והלכה", "לה", "על", "לבו", "ומת", "חייב", "נתכוון", "להכות", "את", "הגדול", "והיה", "בה", "כדי", "להמית", "את", "הגדול", "והלכה", "לה", "על", "הקטן", "ומת", "חייב", "ר'", "שמעון", "אומר", "אפילו", "נתכוון", "להרוג", "את", "זה", "והרג", "את", "זה", "פטור:"]
def paragraph4 : List String := ["גמ׳", "ר\"ש", "אהייא", "אילימא", "אסיפא", "ר\"ש", "פוטר", "מיבעי", "ליה"]

def words : List String := paragraph3 ++ paragraph4
abbrev liable (lethalAtAim sameVictim shimon : Bool) := lethalAtAim && (sameVictim || !shimon)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 46).take 2 = ["ר\"ש", "אהייא"]) else
  false

theorem textualCase (l v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 11).take 6 = ["והלכה", "לה", "על", "לבו", "ומת", "חייב"]) ∧
    (liable l v false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases v <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 50).take 4 = ["ר\"ש", "פוטר", "מיבעי", "ליה"]) ∧
    (liable l false true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BlowAimedAtTheLoinsStruckTheHeart
