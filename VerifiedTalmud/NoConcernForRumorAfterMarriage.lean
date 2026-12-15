import VerifiedTalmud.Catalog
/-! 88b:15–16. The flags mark a rumor after marriage and a rumor of betrothal. No rumor after marriage is regarded. Same flags. It speaks of a woman rumored betrothed and then divorced, before marriage. -/
namespace Talmud.NoConcernForRumorAfterMarriage
open Catalog

def paragraph15 : List String := ["גמ׳", "ואסרינן", "לה", "אגברא", "והא", "אמר", "רב", "אשי", "כל", "קלא", "דבתר", "נישואין", "לא", "חיישינן", "ליה"]
def paragraph16 : List String := ["ה\"ק", "יצא", "שמה", "בעיר", "מקודשת", "הרי", "זו", "מקודשת", "מקודשת", "ומגורשת"]

def words : List String := paragraph15 ++ paragraph16
abbrev rumorCounts (afterMarriage betrothalRumor : Bool) : Bool := !afterMarriage && betrothalRumor

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 8).take 7 = ["כל", "קלא", "דבתר", "נישואין", "לא", "חיישינן", "ליה"]) ∧
    (rumorCounts true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 23).take 2 = ["מקודשת", "ומגורשת"]) ∧
    (rumorCounts false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoConcernForRumorAfterMarriage
