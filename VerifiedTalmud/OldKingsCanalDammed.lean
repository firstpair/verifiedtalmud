import VerifiedTalmud.Catalog
/-! 106b:9. The first flag marks the damming of the canal, the second that it struck the whole district. Rava ruled it a regional calamity and told the owner to reduce the rent. The flags mark a regional calamity, rent paid in money, and Rabbi Yehuda’s view in the mishna that a money lease is not reduced. Rava’s ruling for a lease in zuz deducts, which follows the first tanna. -/
namespace Talmud.OldKingsCanalDammed
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "אם", "קבלה", "ממנו", "במעות:", "ההוא", "גברא", "דקביל", "ארעא", "למיזרעה", "בהו", "תומי", "אגודא", "דנהר", "מלכא", "סבא", "בזוזי", "איסתכר", "נהר", "מלכא", "סבא", "אתא", "לקמיה", "דרבא", "אמר", "ליה", "נהר", "מלכא", "סבא", "לא", "עביד", "דמיסכר", "מכת", "מדינה", "היא", "זיל", "נכי", "ליה"]

abbrev deducts (regional paidInMoney yehudaView : Bool) := regional && !(paidInMoney && yehudaView)
abbrev regionalBlow (canalDammed wholeDistrict : Bool) := canalDammed && wholeDistrict

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 24).take 2 = ["לקמיה", "דרבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 34).take 6 = ["מכת", "מדינה", "היא", "זיל", "נכי", "ליה"]) ∧
    (regionalBlow true true = true ∧ regionalBlow true false = false ∧ regionalBlow false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m y : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 6 = ["רבי", "יהודה", "אומר", "אם", "קבלה", "ממנו"]) ∧
    (deducts true true true = false ∧ deducts true true false = true ∧ deducts false m y = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases y <;> decide

end Talmud.OldKingsCanalDammed
