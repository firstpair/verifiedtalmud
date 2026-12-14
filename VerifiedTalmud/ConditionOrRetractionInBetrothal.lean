import VerifiedTalmud.Catalog
/-! 59b:16–17. The first flag marks reading his words as a condition and the second that he retracted within thirty days. Shmuel is sure it is a condition, so the first betrothal stands unless he retracts; Rav is unsure. The first flag marks Rabbi’s view and the second the clause “from today”. The Sages call it doubtful; Rabbi calls such a bill valid. -/
namespace Talmud.ConditionOrRetractionInBetrothal
open Catalog

def paragraph16 : List String := ["לרב", "מספקא", "ליה", "אי", "תנאה", "הואי", "אי", "חזרה", "הואי", "לשמואל", "פשיטא", "ליה", "דתנאה", "הואי"]
def paragraph17 : List String := ["ובפלוגתא", "דהני", "תנאי", "דתניא", "מהיום", "ולאחר", "מיתה", "גט", "ואינו", "גט", "דברי", "חכמים", "רבי", "אומר", "כזה", "גט"]

def words : List String := paragraph16 ++ paragraph17
abbrev betrothalStands (isCondition retracted : Bool) := isCondition && !retracted
abbrev validDivorce (rebbiView fromToday : Bool) := rebbiView && fromToday

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["לרב", "מספקא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["לשמואל"]) else
  if p = «rabi» then decide ((words.drop 26).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 5 = ["לשמואל", "פשיטא", "ליה", "דתנאה", "הואי"]) ∧
    (betrothalStands true r = !r ∧ betrothalStands false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 26).take 4 = ["רבי", "אומר", "כזה", "גט"]) ∧
    (validDivorce true t = t ∧ validDivorce false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ConditionOrRetractionInBetrothal
