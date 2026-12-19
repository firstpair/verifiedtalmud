import VerifiedTalmud.Catalog
/-! 31a:10. Rabbi Yoḥanan assigns the passages to different views. Test the classification of the intervening benefit and the permission to redeem separately. The exceptional permission alone cannot settle classification as interest. Rabbi Yehuda invokes Boetius ben Zenon’s transaction under Rabbi Elazar ben Azarya. On the rejoinder the seller ate the produce, so the example cannot show permission for the buyer to enjoy it. -/
namespace Talmud.InterestAndARescindedSale
open Catalog

def words : List String := ["הרי", "זו", "כמין", "רבית", "וכו':", "והתניא", "הרי", "זו", "רבית", "גמורה", "אלא", "שהתורה", "התירתו"]

def context31ap11 : List String := ["אמר", "רבי", "יוחנן", "לא", "קשיא", "הא", "רבי", "יהודה", "והא", "רבנן", "דתניא", "הרי", "שהיה", "נושה", "בחבירו", "מנה", "ועשה", "לו", "שדהו", "מכר", "בזמן", "שהמוכר", "אוכל", "פירות", "מותר", "לוקח", "אוכל", "פירות", "אסור"]
def context31ap12 : List String := ["רבי", "יהודה", "אומר", "אף", "בזמן", "שהלוקח", "אוכל", "פירות", "מותר", "אמר", "רבי", "יהודה", "מעשה", "בביתוס", "בן", "זונין", "שעשה", "שדהו", "מכר", "על", "פי", "ר\"א", "בן", "עזריה", "ולוקח", "אוכל", "פירות", "היה", "אמרו", "לו", "משם", "ראייה", "מוכר", "אוכל", "פירות", "היה", "ולא", "לוקח"]
def description (fullInterest : Bool) := (fullInterest,true)
def precedent (buyerEnjoyed rulePermits : Bool) := buyerEnjoyed && rulePermits
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context31ap11.drop 0).take 3 = ["אמר", "רבי", "יוחנן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context31ap12.drop 0).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context31ap12.drop 19).take 5 = ["על", "פי", "ר\"א", "בן", "עזריה"]) else
  if p = «boetius-b-zenon» then decide ((context31ap12.drop 13).take 3 = ["בביתוס", "בן", "זונין"]) else
  false

theorem textualCase (full : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["הרי", "זו", "כמין", "רבית"] ∧
     (words.drop 6).take 7 = ["הרי", "זו", "רבית", "גמורה", "אלא", "שהתורה", "התירתו"]) ∧
    ((description full).2 = true ∧ (description full).1 ≠ (description (!full)).1) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

theorem consequence (permits : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «boetius-b-zenon» = true ∧
     (words.drop 6).take 4 = ["הרי", "זו", "רבית", "גמורה"]) ∧
    (((context31ap12.drop 32).take 6 = ["מוכר", "אוכל", "פירות", "היה", "ולא", "לוקח"]) ∧ (precedent false permits = false ∧ precedent true permits = permits)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases permits <;> decide

end Talmud.InterestAndARescindedSale
