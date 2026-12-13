import VerifiedTalmud.Catalog
/-! 103a:7. Rabbi Yoḥanan reports Rabbi Shimon’s reading of Ahaz. Holding the sacrifice fixed, the prediction fails precisely when the premise of aid to Damascus is accepted but the expected aid to Ahaz does not follow. No assignment of the two premises makes the failed prediction compatible with a rule that guarantees aid on those very premises. -/
namespace Talmud.AhazFailedInference
open Catalog

def words : List String := ["וא\"ר", "יוחנן", "משום", "רשב\"י", "מאי", "דכתיב", "(משלי", "כט,", "ט)", "איש", "חכם", "נשפט", "את", "איש", "אויל", "ורגז", "ושחק", "ואין", "נחת", "אמר", "הקב\"ה", "כעסתי", "על", "אחז", "ונתתיו", "ביד", "מלכי", "דמשק", "זיבח", "וקיטר", "[לאלהיהם]", "שנאמר", "(דברי", "הימים", "ב", "כח,", "כג)", "ויזבח", "לאלהי", "דרמשק", "המכים", "בו", "ויאמר", "[כי]", "אלהי", "מלכי", "ארם", "הם", "מעזרים", "אותם", "להם", "אזבח", "ויעזרוני", "והם", "היו", "[לו]", "להכשילו", "ולכל", "ישראל"]

def predicted (aidToDamascus sacrifice : Bool) := aidToDamascus && sacrifice
def defeated (aid sacrifice outcome : Bool) := predicted aid sacrifice && !outcome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["רשב\"י"]) else
  if p = «ahaz» then decide ((words.drop 23).take 1 = ["אחז"]) else
  false

theorem textualCase (premise aid : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 44).take 9 = ["אלהי", "מלכי", "ארם", "הם", "מעזרים", "אותם", "להם", "אזבח", "ויעזרוני"] ∧
     (words.drop 53).take 6 = ["והם", "היו", "[לו]", "להכשילו", "ולכל", "ישראל"]) ∧
    (defeated premise true aid = true ↔ premise = true ∧ aid = false) := by
  refine ⟨by decide, ?_⟩
  cases premise <;> cases aid <;> decide

theorem consequence (a s outFlag : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «ahaz» = true ∧
     (words.drop 28).take 3 = ["זיבח", "וקיטר", "[לאלהיהם]"] ∧
     (words.drop 50).take 3 = ["להם", "אזבח", "ויעזרוני"] ∧
     (words.drop 56).take 3 = ["להכשילו", "ולכל", "ישראל"]) ∧
    (defeated a s outFlag = true → ¬ (predicted a s = true → outFlag = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> cases outFlag <;> decide

end Talmud.AhazFailedInference
