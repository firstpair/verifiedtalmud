import VerifiedTalmud.Catalog
/-! 101a:7–9. Abaye’s master is Rabba, written “Mar” and not linked. The first flag marks one of the three listed exceptions, the second says Rav is the stricter. Outside the exceptions, where Rav is stricter, he followed Rav; in the three he followed Shmuel. He followed Rav’s stringencies but not his leniencies, so where Rav is lenient he did not follow Rav and took the stricter view, here Shmuel’s. -/
namespace Talmud.RabbaFollowedRavsStringencies
open Catalog

def paragraph7 : List String := ["איני", "והאמר", "אביי", "כל", "מילי", "דמר", "הוה", "עביד", "כרב", "לבר", "מהני", "תלת", "דעביד", "כשמואל", "מתירין", "מבגד", "לבגד", "ומדליקין", "מנר", "לנר", "והלכה", "כר\"ש", "בגרירה"]
def paragraph8 : List String := ["דתניא", "ר\"ש", "אומר", "גורר", "אדם", "מטה", "כסא", "וספסל", "בשבת", "ובלבד", "שלא", "יתכוין", "לעשות", "חריץ"]
def paragraph9 : List String := ["כחומרי", "דרב", "הוה", "עביד", "כקולי", "דרב", "לא", "הוה", "עביד"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def guideOf (exception ravStringent : Bool) : Person := if exception then «shmuel-(amora)» else if ravStringent then «rav» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 3 = ["והאמר", "אביי", "כל"]) else
  if p = «rav» then decide ((words.drop 6).take 3 = ["הוה", "עביד", "כרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["דעביד", "כשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 3).take 11 = ["כל", "מילי", "דמר", "הוה", "עביד", "כרב", "לבר", "מהני", "תלת", "דעביד", "כשמואל"]) ∧
    (guideOf true s = «shmuel-(amora)» ∧ guideOf false true = «rav») := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 37).take 9 = ["כחומרי", "דרב", "הוה", "עביד", "כקולי", "דרב", "לא", "הוה", "עביד"]) ∧
    (guideOf false false = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbaFollowedRavsStringencies
