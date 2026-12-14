import VerifiedTalmud.Catalog
/-! 36b:19–20. The flags mark labor in the days of ziva and in the days of menstruation. Reish Lakish reads the verse as labor in the days of ziva, and the Gemara asks why not menstruation. “As in her menstruation” and not as in her ziva implies that labor blood in the days of ziva is pure, and not in the days of menstruation. -/
namespace Talmud.LaborPainsInTheDaysOfZiva
open Catalog

def paragraph19 : List String := ["אמר", "ר\"ל", "אמר", "קרא", "תשב", "יש", "לך", "ישיבה", "אחרת", "שהיא", "כזו", "ואיזו", "זו", "זו", "קושי", "בימי", "זיבה", "ואימא", "זו", "קושי", "בימי", "נדה"]
def paragraph20 : List String := ["אלא", "אמר", "אבוה", "דשמואל", "אמר", "קרא", "(ויקרא", "יב,", "ה)", "וטמאה", "שבועים", "כנדתה", "ולא", "כזיבתה", "מכלל", "דזיבתה", "טהור", "ואיזו", "זו", "זו", "קושי", "בימי", "זיבה"]

def words : List String := paragraph19 ++ paragraph20
abbrev pureLabor (inZivaDays inNiddaDays : Bool) := inZivaDays && !inNiddaDays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 1 = ["ר\"ל"]) else
  if p = «avuha-di-shmuel» then decide ((words.drop 24).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     (words.drop 13).take 4 = ["זו", "קושי", "בימי", "זיבה"]) ∧
    (pureLabor true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «avuha-di-shmuel» = true ∧
     (words.drop 31).take 5 = ["וטמאה", "שבועים", "כנדתה", "ולא", "כזיבתה"]) ∧
    (pureLabor false n = false ∧ pureLabor true true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.LaborPainsInTheDaysOfZiva
