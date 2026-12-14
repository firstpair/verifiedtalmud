import VerifiedTalmud.Catalog
/-! 35a:5–6. A true flag records that they expected him to be disparaged. The speaker is not named in these paragraphs. Count the exodus, the splitting of the sea and the manna. -/
namespace Talmud.CalebQuietsThePeople
open Catalog

def paragraph5 : List String := ["אמר", "אי", "משתעינא", "אמרי", "בי", "מילתא", "וחסמין", "לי", "אמר", "להן", "וכי", "זו", "בלבד", "עשה", "לנו", "בן", "עמרם", "סברי", "בגנותיה", "קא", "משתעי", "אישתיקו"]
def paragraph6 : List String := ["אמר", "להו", "הוציאנו", "ממצרים", "וקרע", "לנו", "את", "הים", "והאכילנו", "את", "המן", "אם", "יאמר", "עשו", "סולמות", "ועלו", "לרקיע", "לא", "נשמע", "לו", "(במדבר", "יג,", "ל)", "עלה", "נעלה", "וירשנו", "אותה", "וגו'"]

def words : List String := paragraph5 ++ paragraph6
abbrev silent (expectDisparagement : Bool) := expectDisparagement

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 15).take 2 = ["בן", "עמרם"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 17).take 5 = ["סברי", "בגנותיה", "קא", "משתעי", "אישתיקו"]) ∧
    (silent e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 24).take 9 = ["הוציאנו", "ממצרים", "וקרע", "לנו", "את", "הים", "והאכילנו", "את", "המן"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CalebQuietsThePeople
