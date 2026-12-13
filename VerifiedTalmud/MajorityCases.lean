import VerifiedTalmud.Catalog
/-! 18a:6. TEXT Distinguish the enumeration from its first gloss. -/
namespace Talmud.MajorityCases
open Catalog

def words : List String := ["אמר", "רבי", "יוחנן", "בשלשה", "מקומות", "הלכו", "בו", "חכמים", "אחר", "הרוב", "ועשאום", "כודאי", "מקור", "שליא", "חתיכה", "מקור", "הא", "דאמרן"]

def items := (words.drop 12).take 3
def report (p : Person) := p = «rabbi-yochanan-b-napacha» ∧ words[2]? = some "יוחנן" ∧ words[11]? = some "כודאי"

theorem three : report «rabbi-yochanan-b-napacha» ∧ items.Nodup ∧ items.length = 3 ∧
    items = ["מקור","שליא","חתיכה"] := by unfold report; decide

theorem repeatFirst : report «rabbi-yochanan-b-napacha» ∧ words[15]? = items.head? ∧
    ¬ ((words.drop 12).take 4).Nodup := by unfold report; decide

end Talmud.MajorityCases
