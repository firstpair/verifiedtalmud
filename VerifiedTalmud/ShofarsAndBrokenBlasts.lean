import VerifiedTalmud.Catalog
/-! 17b:1–2. The man was told to sound a thousand shofar blasts over forty days; the model spreads them evenly. The flags mark death and poverty. Rav Yitzḥak son of Rav Yehuda cites this to explain the broken blasts that bring down high houses. The person is spared only if neither comes. -/
namespace Talmud.ShofarsAndBrokenBlasts
open Catalog

def paragraph1 : List String := ["ואחתיה", "בי", "קברי", "וקרי", "ביה", "אלפא", "שפורי", "בארבעין", "יומין", "אזיל", "עביד", "הכי", "פקע", "כדא", "ומית", "אלמא", "מאי", "שפורי", "שנפרעין", "ממנו"]
def paragraph2 : List String := ["מאי", "תברא", "אמר", "רב", "יצחק", "בריה", "דרב", "יהודה", "תברי", "בתי", "רמי", "דתניא", "אמר", "רבן", "שמעון", "בן", "גמליאל", "כל", "מקום", "שנתנו", "חכמים", "עיניהם", "או", "מיתה", "או", "עוני:"]

def words : List String := paragraph1 ++ paragraph2
abbrev struck (death poverty : Bool) := death || poverty

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 22).take 6 = ["אמר", "רב", "יצחק", "בריה", "דרב", "יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 32).take 5 = ["אמר", "רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (blasts days : Nat) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 6 = ["וקרי", "ביה", "אלפא", "שפורי", "בארבעין", "יומין"]) ∧
    (blasts = 1000 → days = 40 → days * 25 = blasts) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d p : Bool) :
    (inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 37).take 9 = ["כל", "מקום", "שנתנו", "חכמים", "עיניהם", "או", "מיתה", "או", "עוני:"]) ∧
    (struck d p = false ↔ d = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

end Talmud.ShofarsAndBrokenBlasts
