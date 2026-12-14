import VerifiedTalmud.Catalog
/-! 28b:11–12. One may make five, six or eight branches but not seven, the number of the Temple candelabrum. The first flag marks his view, the second a wooden candelabrum; he forbids even wood, as the Hasmonean kings used it. -/
namespace Talmud.NoSevenBranchedCandelabrum
open Catalog

def paragraph11 : List String := ["ותניא", "אידך", "לא", "יעשה", "אדם", "בית", "תבנית", "היכל", "אכסדרה", "כנגד", "אולם", "חצר", "כנגד", "עזרה", "שלחן", "כנגד", "שלחן", "מנורה", "כנגד", "מנורה", "אבל", "עושה", "הוא", "של", "חמשה", "ושל", "ששה", "ושל", "שמנה", "ושל", "שבעה", "לא", "יעשה", "ואפילו", "משאר", "מיני", "מתכות"]
def paragraph12 : List String := ["ר'", "יוסי", "בר", "רבי", "יהודה", "אומר", "אף", "של", "עץ", "לא", "יעשה", "כדרך", "שעשו", "מלכי", "בית", "חשמונאי", "אמרו", "לו", "משם", "ראיה", "שפודים", "של", "ברזל", "היו", "וחיפום", "בבעץ", "העשירו", "עשאום", "של", "כסף", "חזרו", "והעשירו", "עשאום", "של", "זהב"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayFashion (branches : Nat) : Bool := branches != 7
abbrev woodAllowed (followsYose madeOfWood : Bool) := !(followsYose && madeOfWood)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 37).take 5 = ["ר'", "יוסי", "בר", "רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 20).take 9 = ["אבל", "עושה", "הוא", "של", "חמשה", "ושל", "ששה", "ושל", "שמנה"]) ∧
    (mayFashion 5 = true ∧ mayFashion 6 = true ∧ mayFashion 8 = true ∧ mayFashion 7 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 43).take 5 = ["אף", "של", "עץ", "לא", "יעשה"]) ∧
    (woodAllowed true w = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoSevenBranchedCandelabrum
