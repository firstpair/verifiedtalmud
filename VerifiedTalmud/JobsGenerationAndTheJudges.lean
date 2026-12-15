import VerifiedTalmud.Catalog
/-! 15b:9–10. The first flag marks a judge who rebukes, the second people who throw the rebuke back at him. Rabbi Yoḥanan reads Job 27:12 and Song of Songs 7:1 as showing that Job’s generation was awash in licentiousness; where no one answers back, the generation has not judged its judges. The flags are as before. When the judge said “remove the splinter from between your eyes”, the people answered “remove the beam from between your eyes”; a rebuke met by retort is a generation judging its judges. -/
namespace Talmud.JobsGenerationAndTheJudges
open Catalog

def paragraph9 : List String := ["א\"ר", "יוחנן", "דורו", "של", "איוב", "שטוף", "בזמה", "היה", "שנאמר", "הן", "אתם", "כולכם", "חזיתם", "ולמה", "זה", "הבל", "תהבלו", "וכתיב", "(שיר", "השירים", "ז,", "א)", "שובי", "שובי", "השולמית", "שובי", "שובי", "ונחזה", "בך", "אימא", "בנבואה", "דכתיב", "(ישעיהו", "א,", "א)", "חזון", "ישעיהו", "בן", "אמוץ", "א\"כ", "למה", "זה", "הבל", "תהבלו", "למה", "לי"]
def paragraph10 : List String := ["וא\"ר", "יוחנן", "מאי", "דכתיב", "(רות", "א,", "א)", "ויהי", "בימי", "שפוט", "השופטים", "דור", "ששופט", "את", "שופטיו", "אומר", "לו", "טול", "קיסם", "מבין", "(עיניך)", "אומר", "לו", "טול", "קורה", "מבין", "עיניך", "אמר", "לו", "(ישעיהו", "א,", "כב)", "כספך", "היה", "לסיגים", "אמר", "לו", "סבאך", "מהול", "במים"]

def words : List String := paragraph9 ++ paragraph10
abbrev judgedItsJudges (judgeRebukes peopleRetort : Bool) : Bool := judgeRebukes && peopleRetort

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["דורו", "של", "איוב", "שטוף", "בזמה", "היה"]) ∧
    (judgedItsJudges r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 57).take 4 = ["דור", "ששופט", "את", "שופטיו"]) ∧
    (judgedItsJudges true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.JobsGenerationAndTheJudges
