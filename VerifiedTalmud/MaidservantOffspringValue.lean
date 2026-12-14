import VerifiedTalmud.Catalog
/-! 49a:5. The flags mark the two victims that the ruling compares. Rav Pappa compares the case to damage to a pregnant donkey. The model is symmetric in the two. -/
namespace Talmud.MaidservantOffspringValue
open Catalog

def words : List String := ["אמר", "רב", "פפא", "שור", "שנגח", "את", "השפחה", "ויצאו", "ילדיה", "משלם", "דמי", "ולדות", "מאי", "טעמא", "חמרתא", "מעברתא", "בעלמא", "הוא", "דאזיק", "דאמר", "קרא", "(בראשית", "כב,", "ה)", "שבו", "לכם", "פה", "עם", "החמור", "עם", "הדומה", "לחמור:"]

abbrev paysOffspring (maidservant donkey : Bool) := maidservant || donkey

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 1 = ["פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 9).take 3 = ["משלם", "דמי", "ולדות"]) ∧
    (paysOffspring true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (m d : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 14).take 5 = ["חמרתא", "מעברתא", "בעלמא", "הוא", "דאזיק"]) ∧
    (paysOffspring m d = paysOffspring d m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases d <;> decide

end Talmud.MaidservantOffspringValue
