import VerifiedTalmud.Catalog
/-! 12a:10–11. In the report before Rabbi Yohanan count two cooking and two eating grounds. This counts the report without deciding the subsequent dispute. The final verb starts another item. Use the announced total without supplying its missing continuation. -/
namespace Talmud.CountingTheIncompleteFestivalList
open Catalog

def paragraph10 : List String := ["ואף", "ר'", "יוחנן", "סבר", "במתוך", "שהותרה", "הוצאה", "לצורך", "הותרה", "נמי", "שלא", "לצורך", "פליגי", "דתני", "תנא", "קמיה", "דר'", "יוחנן", "המבשל", "גיד", "הנשה", "בחלב", "ביום", "טוב", "ואכלו", "לוקה", "חמש"]
def paragraph11 : List String := ["לוקה", "משום", "מבשל", "גיד", "ולוקה", "משום", "אוכל", "גיד", "ולוקה", "משום", "מבשל", "בשר", "בחלב", "ולוקה", "משום", "אוכל", "בשר", "בחלב", "ולוקה"]

def words : List String := paragraph10 ++ paragraph11
abbrev listed (cooking eating : Nat) := cooking + eating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 5 = ["דתני", "תנא", "קמיה", "דר'", "יוחנן"] ∧
     (words.drop 25).take 2 = ["לוקה", "חמש"] ∧
     (words.drop 27).take 18 = ["לוקה", "משום", "מבשל", "גיד", "ולוקה", "משום", "אוכל", "גיד", "ולוקה", "משום", "מבשל", "בשר", "בחלב", "ולוקה", "משום", "אוכל", "בשר", "בחלב"]) ∧
    (listed 2 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 25).take 2 = ["לוקה", "חמש"] ∧
     (words.drop 40).take 6 = ["ולוקה", "משום", "אוכל", "בשר", "בחלב", "ולוקה"]) ∧
    (listed 2 2 + n = 5 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold listed; omega

end Talmud.CountingTheIncompleteFestivalList
