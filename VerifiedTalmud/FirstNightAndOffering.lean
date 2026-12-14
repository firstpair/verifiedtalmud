import VerifiedTalmud.Catalog
/-! 8a:10–11. A true flag means dawn has risen, after which he calls it the way of the world. The objection reads the word as two horns. Rav Naḥman bar Yitzḥak notes the written form, which supports one. -/
namespace Talmud.FirstNightAndOffering
open Catalog

def paragraph10 : List String := ["ת\"ר", "יום", "שנברא", "בו", "אדם", "הראשון", "כיון", "ששקעה", "עליו", "חמה", "אמר", "אוי", "לי", "שבשביל", "שסרחתי", "עולם", "חשוך", "בעדי", "ויחזור", "עולם", "לתוהו", "ובוהו", "וזו", "היא", "מיתה", "שנקנסה", "עלי", "מן", "השמים", "היה", "יושב", "בתענית", "ובוכה", "כל", "הלילה", "וחוה", "בוכה", "כנגדו", "כיון", "שעלה", "עמוד", "השחר", "אמר", "מנהגו", "של", "עולם", "הוא", "עמד", "והקריב", "שור", "שקרניו", "קודמין", "לפרסותיו", "שנאמר", "(תהלים", "סט,", "לב)", "ותיטב", "לה'", "משור", "פר", "מקרין", "מפריס"]
def paragraph11 : List String := ["ואמר", "רב", "יהודה", "אמר", "שמואל", "שור", "שהקריב", "אדם", "הראשון", "קרן", "אחת", "היתה", "[לו]", "במצחו", "שנאמר", "ותיטב", "לה'", "משור", "פר", "מקרין", "מפריס", "מקרין", "תרתי", "משמע", "אמר", "רב", "נחמן", "בר", "יצחק", "מקרן", "כתיב"]

def words : List String := paragraph10 ++ paragraph11
abbrev fearsEnd (dawnSeen : Bool) := !dawnSeen

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 4).take 3 = ["אדם", "הראשון", "כיון"]) else
  if p = «eve» then decide ((words.drop 35).take 1 = ["וחוה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 64).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 67).take 1 = ["שמואל"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 89).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «admon» = true ∧
     inPassage «eve» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 43).take 4 = ["מנהגו", "של", "עולם", "הוא"]) ∧
    (fearsEnd d = false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (objected written : Nat) :
    (inPassage «admon» = true ∧
     inPassage «eve» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 72).take 3 = ["קרן", "אחת", "היתה"] ∧
     (words.drop 84).take 3 = ["מקרין", "תרתי", "משמע"] ∧
     (words.drop 92).take 2 = ["מקרן", "כתיב"]) ∧
    (objected = 2 → written = 1 → written < objected) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FirstNightAndOffering
