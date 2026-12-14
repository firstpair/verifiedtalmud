import VerifiedTalmud.Catalog
/-! 49a:9–11. Sages are numbered 0 for Shimon HaTimni and 1 for Rabbi Yehoshua; the flags say the union carries karet and is with the father’s wife (or a closer case). The yevama of one’s father is a karet case adjacent to the mamzer verse. The child is a mamzer only from the union between “he shall not take” and “he shall not uncover”, the father’s wife; Abaye adds that all agree about a menstruating woman. -/
namespace Talmud.MamzerFromKaretOrFathersWife
open Catalog

def paragraph9 : List String := ["ושמעון", "התימני", "סבר", "לה", "כרבנן", "דאמרי", "בשומרת", "יבם", "של", "אביו", "הכתוב", "מדבר", "דהויא", "לה", "חייבי", "כריתות", "וסמיך", "ליה", "לא", "יבא", "ממזר", "אלמא", "מחייבי", "כריתות", "הוי", "ממזר"]
def paragraph10 : List String := ["ורבי", "יהושע", "לכתוב", "רחמנא", "לא", "יגלה", "לא", "יקח", "(ולא", "יגלה)", "למה", "לי", "אלא", "לאו", "הכי", "קאמר", "מלא", "יקח", "עד", "לא", "יגלה", "הוי", "ממזר", "טפי", "לא", "הוי", "ממזר"]
def paragraph11 : List String := ["אמר", "אביי", "הכל", "מודים", "בבא", "על", "הנדה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev mamzer (sage : Nat) (karet fathersWife : Bool) : Bool := if sage = 0 then karet else fathersWife

def inPassage (p : Person) : Bool :=
  if p = «shimon-hatimni» then decide ((words.drop 0).take 2 = ["ושמעון", "התימני"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 26).take 2 = ["ורבי", "יהושע"]) else
  if p = «abaye» then decide ((words.drop 53).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (k f : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 21).take 5 = ["אלמא", "מחייבי", "כריתות", "הוי", "ממזר"]) ∧
    (mamzer 0 k f = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases f <;> decide

theorem consequence (k f : Bool) :
    (inPassage «shimon-hatimni» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 42).take 7 = ["מלא", "יקח", "עד", "לא", "יגלה", "הוי", "ממזר"]) ∧
    (mamzer 1 k f = f ∧ mamzer 1 true false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases f <;> decide

end Talmud.MamzerFromKaretOrFathersWife
