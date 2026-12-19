import VerifiedTalmud.Catalog
/-! 100a:17. With no overriding oath, Rabba bar Rav Huna extends Sumakhos to two definite pleadings while Rava restricts division to the case of two uncertain pleadings. The following answer exempts a Torah oath from the proposed division. Under the broad view, this exception alone defeats division on the stated inputs. -/
namespace Talmud.AnOathOverTheSmallerSale
open Catalog

def words : List String := ["תנן", "זה", "אומר", "גדול", "וזה", "אומר", "קטן", "ישבע", "המוכר", "שקטן", "מכר"]

def context100ap18 : List String := ["בשלמא", "לרבא", "דאמר", "כי", "אמר", "סומכוס", "שמא", "ושמא", "אבל", "ברי", "וברי", "לא", "אמר", "מש\"ה", "ישבע", "אלא", "לרבה", "בר", "רב", "הונא", "דאמר", "אין", "אמר", "סומכוס", "אפילו", "ברי", "וברי", "אמאי", "ישבע", "מוכר", "יחלוקו", "מיבעי", "ליה"]
def context100ap19 : List String := ["מודה", "סומכוס", "היכא", "דאיכא", "שבועה", "דאורייתא", "כדבעינן", "למימר", "לקמן:"]
def splitClaim (broad definite bindingOath : Bool) := (broad || !definite) && !bindingOath
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context100ap18.drop 0).take 2 = ["בשלמא", "לרבא"]) else
  if p = «sumkhos» then decide ((context100ap18.drop 3).take 5 = ["כי", "אמר", "סומכוס", "שמא", "ושמא"]) else
  if p = «rabbah-b-rav-huna» then decide ((context100ap18.drop 16).take 4 = ["לרבה", "בר", "רב", "הונא"]) else
  false

theorem textualCase (definite : Bool) :
    (inPassage «rava» = true ∧
     inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 1).take 6 = ["זה", "אומר", "גדול", "וזה", "אומר", "קטן"]) ∧
    (((context100ap18.drop 24).take 9 = ["אפילו", "ברי", "וברי", "אמאי", "ישבע", "מוכר", "יחלוקו", "מיבעי", "ליה"]) ∧ (splitClaim true definite false ≠ splitClaim false definite false ↔ definite = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases definite <;> decide

theorem consequence (definite oath : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 7).take 4 = ["ישבע", "המוכר", "שקטן", "מכר"]) ∧
    (((context100ap19.drop 0).take 6 = ["מודה", "סומכוס", "היכא", "דאיכא", "שבועה", "דאורייתא"]) ∧ (splitClaim true definite oath = false ↔ oath = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases definite <;> cases oath <;> decide

end Talmud.AnOathOverTheSmallerSale
