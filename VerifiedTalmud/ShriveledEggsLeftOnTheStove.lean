import VerifiedTalmud.Catalog
/-! 38a:8–9. The first flag records food that improves as it shrinks, the second that it was left on the stove; hot water does not improve, so it stayed permitted. Overcooked eggs shrink and improve, as Rav Ḥama bar Ḥanina learned when he and Rabbi ate many shrunken eggs. He is taken as Rabbi Ḥama bar Ḥanina, the only catalog entry with that name. -/
namespace Talmud.ShriveledEggsLeftOnTheStove
open Catalog

def paragraph8 : List String := ["איבעיא", "להו", "עבר", "ושהה", "מאי", "מי", "קנסוהו", "רבנן", "או", "לא", "ת\"ש", "דאמר", "שמואל", "בר", "נתן", "א\"ר", "חנינא", "כשהלך", "רבי", "יוסי", "לציפורי", "מצא", "חמין", "שנשתהו", "על", "גבי", "כירה", "ולא", "אסר", "להן", "ביצים", "מצומקות", "שנשתהו", "על", "גבי", "כירה", "ואסר", "להן", "מאי", "לאו", "לאותו", "שבת", "לא", "לשבת", "הבאה"]
def paragraph9 : List String := ["מכלל", "דביצים", "מצומקות", "מצטמקות", "ויפה", "להן", "נינהו", "אין", "דאמר", "רב", "חמא", "בר", "חנינא", "פעם", "אחת", "נתארחתי", "אני", "ורבי", "למקום", "אחד", "והביאו", "לפנינו", "ביצים", "מצומקות", "כעוזרדין", "ואכלנו", "מהן", "הרבה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev yoseForbids (improvesByShrinking leftOnStove : Bool) := improvesByShrinking && leftOnStove

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-natan» then decide ((words.drop 12).take 3 = ["שמואל", "בר", "נתן"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 16).take 2 = ["חנינא", "כשהלך"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 19).take 2 = ["יוסי", "לציפורי"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 55).take 3 = ["חמא", "בר", "חנינא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rebbi-samuel-b-natan» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 21).take 9 = ["מצא", "חמין", "שנשתהו", "על", "גבי", "כירה", "ולא", "אסר", "להן"]) ∧
    (yoseForbids false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rebbi-samuel-b-natan» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-hama-b-r-hanina» = true ∧
     (words.drop 67).take 4 = ["ביצים", "מצומקות", "כעוזרדין", "ואכלנו"]) ∧
    (yoseForbids true true = true ∧ yoseForbids true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShriveledEggsLeftOnTheStove
