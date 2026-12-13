import VerifiedTalmud.Catalog
/-! 78a:9. Zeira bar Ḥama reports different uses of Rabbi Yehoshua ben Levi’s cloth. Three parts of the body are listed for Yom Kippur and one for the Ninth of Av. Both descriptions involve soaking the cloth beforehand. Only the second explicitly names the eyes among the uses the following day. -/
namespace Talmud.FastDayClothReports
open Catalog

def words : List String := ["זעירא", "בר", "חמא", "אושפיזכנין", "דרבי", "אמי", "ורבי", "אסי", "ורבי", "יהושע", "בן", "לוי", "ודכולהו", "רבנן", "דקיסרי", "הוה", "אמר", "ליה", "לרב", "יוסף", "בריה", "דרבי", "יהושע", "בן", "לוי", "בר", "אריא", "תא", "אימא", "לך", "מילתא", "מעליתא", "דהוה", "עביד", "אבוך", "מטפחת", "היה", "לו", "בערב", "יום", "הכפורים", "ושורה", "אותה", "במים", "ועושה", "אותה", "כמין", "כלים", "נגובין", "ולמחר", "מקנח", "בה", "פניו", "ידיו", "ורגליו", "ערב", "תשעה", "באב", "שורה", "אותה", "במים", "ולמחר", "מעבירה", "על", "גבי", "עיניו"]

def namedUses (atonement : Bool) := if atonement then ["פניו","ידיו","ורגליו"] else ["עיניו"]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-zeurah-b-hama» then decide ((words.drop 0).take 3 = ["זעירא", "בר", "חמא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 9).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-zeurah-b-hama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 49).take 6 = ["ולמחר", "מקנח", "בה", "פניו", "ידיו", "ורגליו"] ∧
     (words.drop 61).take 5 = ["ולמחר", "מעבירה", "על", "גבי", "עיניו"]) ∧
    ((namedUses true).length = (namedUses false).length + 2 ∧ (namedUses false).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rebbi-zeurah-b-hama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 35).take 6 = ["מטפחת", "היה", "לו", "בערב", "יום", "הכפורים"] ∧
     (words.drop 55).take 6 = ["ערב", "תשעה", "באב", "שורה", "אותה", "במים"]) ∧
    ("עיניו" ∈ namedUses k ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.FastDayClothReports
