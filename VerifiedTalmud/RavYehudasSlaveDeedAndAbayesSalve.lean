import VerifiedTalmud.Catalog
/-! 86a:2–3. First flag: the slave is declared free of any manumission; second: he is declared free of boils and blemishes. Rav Yehuda’s formula requires both. Ginger, silver slag, sulfur, wine vinegar, olive oil and white naphtha: six; the goose feather only spreads it. -/
namespace Talmud.RavYehudasSlaveDeedAndAbayesSalve
open Catalog

def paragraph2 : List String := ["גופו", "של", "גט", "שחרור", "הרי", "את", "בת", "חורין", "הרי", "את", "לעצמך:", "אתקין", "רב", "יהודה", "בשטר", "זביני", "דעבדי", "עבדא", "דנן", "מוצדק", "לעבדו", "ופטיר", "ועטיר", "מן", "חרורי", "ומן", "עלולי", "ומן", "ערורי", "מלכא", "ומלכתא", "ורשום", "דאיניש", "לא", "אית", "עלוהי", "ומנוק'", "מכל", "מום", "ומן", "שחין", "דנפיק", "עד", "טצהר", "חדת", "ועתיק"]
def paragraph3 : List String := ["מאי", "אסותיה", "אמר", "אביי", "גינברא", "ומרתכא", "וכבריתא", "וחלא", "דחמרא", "ומשחא", "דזיתא", "ונטפיק", "חיורא", "ושייפי", "ליה", "בגדפא", "דאווזא:"]

def words : List String := paragraph2 ++ paragraph3
abbrev deedClean (dismissedFromManumission noBoils : Bool) : Bool := dismissedFromManumission && noBoils
abbrev ingredients : Nat := 6

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 49).take 1 = ["אביי"]) else
  false

theorem textualCase (d b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["אתקין", "רב", "יהודה", "בשטר", "זביני", "דעבדי"]) ∧
    (deedClean true true = true ∧ deedClean d false = false ∧ deedClean false b = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases b <;> decide

theorem consequence (k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 50).take 3 = ["גינברא", "ומרתכא", "וכבריתא"]) ∧
    (ingredients = 6 ∧ (k + 3 = ingredients → k = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold ingredients
  omega

end Talmud.RavYehudasSlaveDeedAndAbayesSalve
