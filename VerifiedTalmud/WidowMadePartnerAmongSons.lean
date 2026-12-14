import VerifiedTalmud.Catalog
/-! 132b:5–6. The flags mark a husband who made her a partner among the sons and one on his deathbed. Rav Yosef bar Minyumi reports Rav Naḥman: she then loses it. The flags mark the partnership and a healthy husband. Rava’s question stays unresolved (teiku), so the model rules a loss only on the deathbed. -/
namespace Talmud.WidowMadePartnerAmongSons
open Catalog

def paragraph5 : List String := ["איתמר", "נמי", "אמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "כיון", "שעשאה", "שותף", "בין", "הבנים", "אבדה", "כתובתה"]
def paragraph6 : List String := ["בעי", "רבא", "בבריא", "היאך", "מי", "אמרינן", "בשכיב", "מרע", "הוא", "דידעה", "דלית", "ליה", "וקמחלה", "אבל", "בבריא", "סברה", "הדר", "קני", "או", "דלמא", "השתא", "מיהת", "לית", "ליה", "תיקו"]

def words : List String := paragraph5 ++ paragraph6
abbrev lost (madePartner onDeathbed : Bool) := madePartner && onDeathbed
abbrev decided (madePartner healthy : Bool) := madePartner && !healthy

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-bar-minyumi» then decide ((words.drop 3).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 7).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 18).take 1 = ["רבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 10).take 7 = ["כיון", "שעשאה", "שותף", "בין", "הבנים", "אבדה", "כתובתה"]) ∧
    (lost true true = true ∧ lost false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-bar-minyumi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["בעי", "רבא", "בבריא", "היאך"]) ∧
    (decided p true = false ∧ decided true false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WidowMadePartnerAmongSons
