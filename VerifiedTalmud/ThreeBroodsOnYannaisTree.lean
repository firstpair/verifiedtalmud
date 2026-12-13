import VerifiedTalmud.Catalog
/-! 44a:6. Ravin reports forty se’ah over three broods from King Yannai’s tree in a month. If the amounts are whole se’ah, one of the broods must account for at least fourteen. If three amounts in whole se’ah are ordered and differ by at most one, Ravin’s total forces thirteen, thirteen and fourteen. The account itself gives only the combined amount. -/
namespace Talmud.ThreeBroodsOnYannaisTree
open Catalog

def words : List String := ["כי", "אתא", "רבין", "אמר", "אילן", "אחד", "היה", "לו", "לינאי", "המלך", "בהר", "המלך", "שהיו", "מורידים", "ממנו", "ארבעים", "סאה", "גוזלות", "משלש", "בריכות", "בחדש", "כי", "אתא", "ר'", "יצחק", "אמר", "עיר", "אחת", "היתה", "בארץ", "ישראל", "וגופנית", "שמה", "שהיו", "בה", "שמנים", "זוגות", "אחים", "כהנים", "נשואים", "לשמנים", "זוגות", "אחיות", "כהנות", "ובדקו", "רבנן", "מסורא", "ועד", "נהרדעא", "ולא", "אשכחו", "בר", "מבנתיה", "דרב", "חסדא", "דהוו", "נסיבן", "לרמי", "בר", "חמא", "ולמר", "עוקבא", "בר", "חמא", "ואע\"ג", "דאינהי", "הוו", "כהנתא", "אינהו", "לא", "הוו", "כהני"]

def yieldTotal (a b c : Nat) := a+b+c = 40

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «yannai» then decide ((words.drop 8).take 2 = ["לינאי", "המלך"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «yannai» = true ∧
     (words.drop 4).take 6 = ["אילן", "אחד", "היה", "לו", "לינאי", "המלך"] ∧
     (words.drop 15).take 6 = ["ארבעים", "סאה", "גוזלות", "משלש", "בריכות", "בחדש"]) ∧
    (yieldTotal a b c → 14 ≤ a ∨ 14 ≤ b ∨ 14 ≤ c) := by
  refine ⟨by decide, ?_⟩
  unfold yieldTotal
  omega

theorem consequence (a b c : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «yannai» = true ∧
     (words.drop 15).take 6 = ["ארבעים", "סאה", "גוזלות", "משלש", "בריכות", "בחדש"]) ∧
    (yieldTotal a b c → a ≤ b → b ≤ c → c ≤ a+1 → a = 13 ∧ b = 13 ∧ c = 14) := by
  refine ⟨by decide, ?_⟩
  unfold yieldTotal
  omega

end Talmud.ThreeBroodsOnYannaisTree
