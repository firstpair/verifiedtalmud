import VerifiedTalmud.Catalog
/-! 62b:4. Under the market-price rule assume supplies are available elsewhere. Both candidate tests allow a fresh payment at that price regardless of the seller’s own inventory. Compare Rabba’s proposed obstacle of conversion from an old debt with a reading that gives stock independent significance. This identifies the challenge before the later resolutions. -/
namespace Talmud.TheMarketPriceAndExistingDebt
open Catalog

def words : List String := ["כיצד", "לקח", "הימנו", "חטים", "בדינר", "זהב", "הכור", "וכן", "השער", "וכו':", "וכי", "אין", "לו", "יין", "מאי", "הוי"]

def context62bp6 : List String := ["אמר", "רבה", "מתניתין", "בבא", "לחוב", "בדמיהן", "עסקינן"]
def context62bp8 : List String := ["א\"ל", "אביי", "אי", "דלא", "כאיסרו", "הבא", "לידו", "מאי", "איריא", "אין", "לו", "אפי'", "יש", "לו", "נמי", "אלא", "אמר", "אביי", "מתני'", "כדתני", "רב", "ספרא", "ברבית", "דבי", "רבי", "חייא"]
def context62bp5 : List String := ["והתניא", "אין", "פוסקין", "על", "הפירות", "עד", "שיצא", "השער", "יצא", "השער", "פוסקין", "אף", "על", "פי", "שאין", "לזה", "יש", "לזה"]
def context62bp7 : List String := ["וכדתניא", "הרי", "שהיה", "נושה", "בחבירו", "מנה", "והלך", "ועמד", "על", "גורנו", "ואומר", "תן", "לי", "מעותי", "שאני", "רוצה", "ליקח", "בהם", "חטים", "אמר", "לו", "חטים", "יש", "לי", "שאני", "נותן", "לך", "צא", "ועשה", "עלי", "כשער", "של", "עכשיו", "ואני", "אעלה", "לך", "כל", "שנים", "עשר", "חדש", "אסור", "דלאו", "כאיסרו", "הבא", "לידו", "דמי"]
def spotTest (market freshPayment : Bool) (_ : Bool) := market && freshPayment
def stockTest (market freshPayment wine : Bool) := market && (freshPayment || wine)
def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((context62bp6.drop 0).take 7 = ["אמר", "רבה", "מתניתין", "בבא", "לחוב", "בדמיהן", "עסקינן"]) else
  if p = «abaye» then decide ((context62bp8.drop 0).take 2 = ["א\"ל", "אביי"]) else
  false

theorem textualCase (market wine : Bool) :
    ((words.drop 1).take 8 = ["לקח", "הימנו", "חטים", "בדינר", "זהב", "הכור", "וכן", "השער"] ∧
     (words.drop 10).take 6 = ["וכי", "אין", "לו", "יין", "מאי", "הוי"]) ∧
    (((context62bp5.drop 8).take 10 = ["יצא", "השער", "פוסקין", "אף", "על", "פי", "שאין", "לזה", "יש", "לזה"]) ∧ (spotTest market true wine = stockTest market true wine ∧ (spotTest market true wine = true ↔ market = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases market <;> cases wine <;> decide

theorem consequence (fresh wine : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 6 = ["וכי", "אין", "לו", "יין", "מאי", "הוי"]) ∧
    (((context62bp7.drop 40).take 6 = ["אסור", "דלאו", "כאיסרו", "הבא", "לידו", "דמי"] ∧ (context62bp8.drop 7).take 8 = ["מאי", "איריא", "אין", "לו", "אפי'", "יש", "לו", "נמי"]) ∧ (spotTest true fresh wine ≠ stockTest true fresh wine ↔ fresh = false ∧ wine = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases fresh <;> cases wine <;> decide

end Talmud.TheMarketPriceAndExistingDebt
