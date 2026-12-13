import VerifiedTalmud.Catalog
/-! 23a:11. TEXT Distinguish the opening list from the subsequent expansion of its first reason. -/
namespace Talmud.FourReasons
open Catalog

def words : List String := ["ומנא", "תימרא", "דחיישינן", "לחשד", "דתניא", "אמר", "רבי", "שמעון", "בשביל", "ארבעה", "דברים", "אמרה", "תורה", "להניח", "פיאה", "בסוף", "שדהו", "מפני", "גזל", "עניים", "ומפני", "ביטול", "עניים", "ומפני", "החשד", "ומשום", "(ויקרא", "יט,", "ט)", "בל", "תכלה", "מפני", "גזל", "עניים"]

def explains (p : Person) := p = «shimon-bar-yochai» ∧ words[7]? = some "שמעון" ∧ words[9]? = some "ארבעה"
def heads := [words[18]?,words[21]?,words[24]?,words[30]?]

theorem four : explains «shimon-bar-yochai» ∧ heads.Nodup ∧ heads =
    [some "גזל",some "ביטול",some "החשד",some "תכלה"] := by unfold explains; decide

theorem repeats : explains «shimon-bar-yochai» ∧ words[19]? = words[22]? ∧
    (words.drop 17).take 3 = (words.drop 31).take 3 ∧ words[18]? ≠ words[21]? := by
  unfold explains; decide

end Talmud.FourReasons
