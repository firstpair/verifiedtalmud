import VerifiedTalmud.Catalog
/-! 55b:6–7. The verse counts all twelve together, which the teaching takes to show Reuben was not excluded. Record the object of his act as explained by Rabbi Shimon ben Elazar, where the bed is Bilhah’s. Rabbi Yonatan’s version speaks of his father’s bed. -/
namespace Talmud.ReubenDidNotSin
open Catalog

def paragraph6 : List String := ["א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "כל", "האומר", "ראובן", "חטא", "אינו", "אלא", "טועה", "שנאמר", "(בראשית", "לה,", "כב)", "ויהיו", "בני", "יעקב", "שנים", "עשר", "מלמד", "שכולן", "שקולים", "כאחת", "אלא", "מה", "אני", "מקיים", "(בראשית", "לה,", "כב)", "וישכב", "את", "בלהה", "פילגש", "אביו", "מלמד", "שבלבל", "מצעו", "של", "אביו", "ומעלה", "עליו", "הכתוב", "כאילו", "שכב", "עמה"]
def paragraph7 : List String := ["תניא", "ר\"ש", "בן", "אלעזר", "אומר", "מוצל", "אותו", "צדיק", "מאותו", "עון", "ולא", "בא", "מעשה", "זה", "לידו", "אפשר", "עתיד", "זרעו", "לעמוד", "על", "הר", "עיבל", "ולומר", "(דברים", "כז,", "כ)", "ארור", "שוכב", "עם", "אשת", "אביו", "ויבא", "חטא", "זה", "לידו", "אלא", "מה", "אני", "מקיים", "וישכב", "את", "בלהה", "פילגש", "אביו", "עלבון", "אמו", "תבע", "אמר", "אם", "אחות", "אמי", "היתה", "צרה", "לאמי", "שפחת", "אחות", "אמי", "תהא", "צרה", "לאמי", "עמד", "ובלבל", "את", "מצעה"]

def words : List String := paragraph6 ++ paragraph7
abbrev counted (sons : Nat) := sons
abbrev act (p : Person) : Option Person := if p = «reuben» then some «bilhah» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 1).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «reuben» then decide ((words.drop 8).take 1 = ["ראובן"]) else
  if p = «bilhah» then decide ((words.drop 35).take 1 = ["בלהה"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 51).take 2 = ["בן", "אלעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «reuben» = true ∧
     inPassage «bilhah» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 17).take 5 = ["ויהיו", "בני", "יעקב", "שנים", "עשר"]) ∧
    (n = 12 → counted n = 11 + 1) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «reuben» = true ∧
     inPassage «bilhah» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 103).take 6 = ["שפחת", "אחות", "אמי", "תהא", "צרה", "לאמי"] ∧
     (words.drop 109).take 4 = ["עמד", "ובלבל", "את", "מצעה"]) ∧
    (act «reuben» = some «bilhah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReubenDidNotSin
