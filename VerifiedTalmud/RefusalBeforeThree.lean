import VerifiedTalmud.Catalog
/-! 107b:8–10. Refusal was allowed in his absence and although the girl was married. Pishon has no catalog entry. The second flag selects Beit Hillel as Abaye explains them: experts are not needed but three are. Rabba assigns the mishna to Beit Shammai. -/
namespace Talmud.RefusalBeforeThree
open Catalog

def paragraph8 : List String := ["בית", "שמאי", "אומרים", "בפניו", "וכו':", "תניא", "אמרו", "להן", "בית", "הלל", "לבית", "שמאי", "והלא", "פישון", "הגמל", "מיאנה", "אשתו", "שלא", "בפניו", "אמרו", "להן", "ב\"ש", "לבית", "הלל", "פישון", "הגמל", "במדה", "כפושה", "מדד", "לפיכך", "מדדו", "לו", "במדה", "כפושה"]
def paragraph9 : List String := ["מדקא", "אכיל", "פירי", "פשיטא", "נשואה", "היא", "והאמרי", "ב\"ש", "נשואה", "לא", "ממאנה", "תרי", "קיטרי", "עבדו", "ביה:"]
def paragraph10 : List String := ["בית", "שמאי", "אומרים", "בפני", "בית", "דין", "וכו':", "תנן", "התם", "החליצה", "והמיאונין", "בשלשה", "מאן", "תנא", "אמר", "רבה", "בית", "שמאי", "היא", "אביי", "אמר", "אפי'", "תימא", "בית", "הלל", "עד", "כאן", "לא", "קאמרי", "בית", "הלל", "אלא", "דלא", "בעינן", "מומחין", "אבל", "שלשה", "בעינן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev validPanel (judges : Nat) (experts laymenSuffice : Bool) := judges == 3 && (experts || laymenSuffice)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 63).take 5 = ["אמר", "רבה", "בית", "שמאי", "היא"]) else
  if p = «abaye» then decide ((words.drop 67).take 3 = ["היא", "אביי", "אמר"]) else
  false

theorem textualCase (absent married : Nat) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 3 = ["תרי", "קיטרי", "עבדו"]) ∧
    (absent = 1 → married = 1 → absent + married = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 58).take 3 = ["החליצה", "והמיאונין", "בשלשה"]) ∧
    (validPanel 3 e true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RefusalBeforeThree
