import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 33b:18. Hold the ordinary conditions of final sale fixed. The perpetual redemption clause overrides the time limit in the Levitical case. Rav Kahana considers the order of settlement and wall construction. A later solution is stated before Rav Pappa. Leave the historical case open and test when the house would otherwise be subject to final sale. -/
namespace Talmud.PerpetualRedemptionInAWalledTown
open Catalog

def words : List String := ["לפי", "שנאמר", "(ויקרא", "כה,", "ל)", "וקם", "הבית", "אשר", "בעיר", "אשר", "לו", "חומה", "לצמיתות", "יכול", "אף", "זה", "כן", "תלמוד", "לאמר", "גאולת", "עולם", "תהיה", "ללוים"]
def context33bp20 : List String := ["אמר", "רב", "כהנא", "לא", "קשיא", "כאן", "שהוקף", "ולבסוף", "ישב", "כאן", "שישב", "ולבסוף", "הוקף"]
def context33bp24 : List String := ["תרגמה", "רב", "יוסף", "בריה", "דרב", "סלא", "חסידא", "קמיה", "דרב", "פפא", "כגון", "שנפלו", "להן"]


def finalSale (levite expired qualifies : Bool) := qualifies && expired && !levite

def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context33bp20.drop 0).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rav-pappa» then decide ((context33bp24.drop 7).take 3 = ["קמיה", "דרב", "פפא"]) else
  false

theorem exception (elapsed : Bool) :
    ((words.drop 5).take 8 = ["וקם", "הבית", "אשר", "בעיר", "אשר", "לו", "חומה", "לצמיתות"] ∧
     (words.drop 19).take 4 = ["גאולת", "עולם", "תהיה", "ללוים"]) ∧
    (finalSale true elapsed true = false ∧ finalSale false elapsed true = elapsed) := by
  refine ⟨by decide, ?_⟩
  cases elapsed <;> decide

theorem premise (expired qualifies : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["יכול", "אף", "זה", "כן"]) ∧
    (finalSale false expired qualifies ≠ finalSale true expired qualifies ↔ expired = true ∧ qualifies = true) := by
  refine ⟨by decide, ?_⟩
  cases expired <;> cases qualifies <;> decide

end Talmud.PerpetualRedemptionInAWalledTown
