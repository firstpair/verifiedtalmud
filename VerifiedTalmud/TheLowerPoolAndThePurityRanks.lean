import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:1, 19b:2, 19b:3. The sentence starts on the preceding side with Rabbi Yehuda. Take the lower pool as available and the full middle pool as given. The express refusal to extend upward separates Rabbi Yehuda from Rabbi Meir. In the proposed reading the Sages preserve the distinction between ordinary food and tithe while Rabbi Meir identifies the two ranks. Hold the remaining ranks constant. The shorter listing suggests switching to Rabbi Meir. Rav Aḥa bar Adda’s alternative counts five in the latter clause. The number of levels agrees with the opening exactly on that reading. -/
namespace Talmud.TheLowerPoolAndThePurityRanks
open Catalog

def paragraph1 : List String := ["מאיר", "היה", "אומר", "מטביל", "בעליונה", "ואני", "אומר", "בתחתונה", "ולא", "בעליונה", "א\"ל", "אי", "תניא", "תניא:"]
def paragraph2 : List String := ["הטובל", "לחולין", "והוחזק", "לחולין", "כו':", "מני", "מתניתין", "רבנן", "היא", "דשני", "להו", "בין", "חולין", "למעשר"]
def paragraph3 : List String := ["אימא", "סיפא", "בגדי", "עם", "הארץ", "מדרס", "לפרושין", "בגדי", "פרושין", "מדרס", "לאוכלי", "תרומה"]
def context19ap22 : List String := ["והתניא", "רבי", "יהודה", "אומר"]
def context19bp5 : List String := ["רב", "אחא", "בר", "אדא", "מתני", "לה", "בסיפא", "חמש", "מעלות", "ומוקי", "לה", "כולה", "כרבנן"]
def context19ap21 : List String := ["א\"ל", "תניתוה", "שלש", "גממיות", "בנחל", "העליונה", "התחתונה", "והאמצעית", "העליונה", "והתחתונה", "של", "עשרים", "עשרים", "סאה", "והאמצעית", "של", "ארבעים", "סאה", "וחרדלית", "של", "גשמים", "עוברת", "ביניהן", "רבי", "יהודה", "אומר", "מאיר", "היה", "אומר", "מטביל", "בעליונה"]
def context19bp4 : List String := ["אתאן", "לר'", "מאיר", "דאמר", "חולין", "ומעשר", "כהדדי", "נינהו", "רישא", "רבנן", "וסיפא", "ר'", "מאיר", "אין", "רישא", "רבנן", "וסיפא", "ר'", "מאיר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3

def pool (upper meir : Bool) := !upper || meir
def levels (distinguish : Bool) := if distinguish then 5 else 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context19ap22.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["מאיר"]) else
  if p = «rav-aha-b-adda» then decide ((context19bp5.drop 0).take 4 = ["רב", "אחא", "בר", "אדא"]) else
  false

theorem upperPool (upper : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context19ap21.drop 14).take 4 = ["והאמצעית", "של", "ארבעים", "סאה"] ∧
     (words.drop 3).take 7 = ["מטביל", "בעליונה", "ואני", "אומר", "בתחתונה", "ולא", "בעליונה"]) ∧
    (pool upper true ≠ pool upper false ↔ upper = true) := by
  refine ⟨by decide, ?_⟩
  cases upper <;> decide

theorem ranks (split : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (context19bp4.drop 8).take 5 = ["רישא", "רבנן", "וסיפא", "ר'", "מאיר"] ∧
     (words.drop 23).take 5 = ["דשני", "להו", "בין", "חולין", "למעשר"]) ∧
    (levels split = levels false + (if split then 1 else 0) ∧ (levels split = 5 ↔ split = true)) := by
  refine ⟨by decide, ?_⟩
  cases split <;> decide

theorem variant (longReading : Bool) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «rabbi-meir» = true ∧
     (context19bp4.drop 8).take 5 = ["רישא", "רבנן", "וסיפא", "ר'", "מאיר"] ∧
     (words.drop 35).take 5 = ["בגדי", "פרושין", "מדרס", "לאוכלי", "תרומה"]) ∧
    ((levels true = levels longReading ↔ longReading = true) ∧ levels false + 1 = levels true) := by
  refine ⟨by decide, ?_⟩
  cases longReading <;> decide

end Talmud.TheLowerPoolAndThePurityRanks
