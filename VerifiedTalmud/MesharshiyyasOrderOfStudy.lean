import VerifiedTalmud.Catalog
/-! 12a:13. The instruction to his son places review of the baraita before approaching the teachers. Watching the teacher’s mouth comes after the initial review and entry. The list records just these three steps. -/
namespace Talmud.MesharshiyyasOrderOfStudy
open Catalog

def words : List String := ["אמר", "להו", "רב", "משרשיא", "לבריה", "כי", "בעיתו", "מיעל", "ומיגמרי", "קמי", "רבייכו", "גרסו", "מתניתא", "ועלו", "לקמי", "רבייכו", "וכי", "יתביתו", "קמיה", "חזו", "לפומיה", "דכתיב", "(ישעיהו", "ל,", "כ)", "והיו", "עיניך", "רואות", "את", "מוריך", "וכי", "גרסיתו", "גרסו", "על", "נהרא", "דמיא", "דכי", "היכי", "דמשכן", "מיא", "משכן", "שמעתתייכו", "ותיבו", "אקילקלי", "דמתא", "מחסיא", "ולא", "תיבו", "אפדני", "דפומבדיתא", "טב", "גלדנא", "סריא", "[דמתא", "מחסיא", "למיכל]", "מכותחא", "דרמי", "כיפי"]

inductive Step where | review | enter | watch deriving DecidableEq
abbrev sequenceOfStudy := [Step.review,.enter,.watch]

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 2).take 2 = ["רב", "משרשיא"]) else
  false

theorem textualCase  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 11).take 5 = ["גרסו", "מתניתא", "ועלו", "לקמי", "רבייכו"]) ∧
    (sequenceOfStudy.take 2 = [.review,.enter]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 16).take 5 = ["וכי", "יתביתו", "קמיה", "חזו", "לפומיה"] ∧
     (words.drop 25).take 5 = ["והיו", "עיניך", "רואות", "את", "מוריך"]) ∧
    (sequenceOfStudy.drop 2 = [.watch] ∧ Step.watch ∉ sequenceOfStudy.take 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MesharshiyyasOrderOfStudy
