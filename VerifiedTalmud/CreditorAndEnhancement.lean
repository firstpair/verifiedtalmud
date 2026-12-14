import VerifiedTalmud.Catalog
/-! 110b:7–8. The flags record whether the debt equals the land and its enhancement together and whether the buyer enhanced the land. When the debt covers both, the creditor takes the enhancement and pays nothing. The same definition. Only when the debt falls short of land and enhancement together does the creditor pay the buyer for the improvement. -/
namespace Talmud.CreditorAndEnhancement
open Catalog

def paragraph7 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "למימרא", "דסבר", "שמואל", "בעל", "חוב", "ללקוחות", "ומי", "אית", "ליה", "שבחא", "ללוקח", "והאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח", "וכי", "תימא", "לא", "קשיא", "כאן", "בשבח", "המגיע", "לכתפים", "כאן", "בשבח", "שאין", "מגיע", "לכתפים", "והא", "מעשים", "בכל", "יום", "וקא", "מגבי", "שמואל", "אפי'", "בשבח", "המגיע", "לכתפים"]
def paragraph8 : List String := ["לא", "קשיא", "הא", "דמסיק", "ביה", "כשיעור", "ארעא", "ושבחא", "הא", "דלא", "מסיק", "ביה", "שיעור", "ארעא", "ושבחא"]

def words : List String := paragraph7 ++ paragraph8
abbrev buyerPaid (debtCoversBoth enhanced : Bool) := enhanced && !debtCoversBoth

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 1 = ["רבינא"]) else
  if p = «rav-ashi» then decide ((words.drop 2).take 2 = ["לרב", "אשי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 7 = ["והאמר", "שמואל", "בעל", "חוב", "גובה", "את", "השבח"]) ∧
    (buyerPaid true e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d e : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 54).take 7 = ["הא", "דלא", "מסיק", "ביה", "שיעור", "ארעא", "ושבחא"]) ∧
    (buyerPaid d e = true ↔ e = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.CreditorAndEnhancement
