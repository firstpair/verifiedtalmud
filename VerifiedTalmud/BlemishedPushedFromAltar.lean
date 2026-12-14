import VerifiedTalmud.Catalog
/-! 84a:8–9. The second flag marks the lenient view about blemished animals. Rabbi Ḥanina the deputy High Priest reports that his father removed them. A true flag means it has come down from the altar. -/
namespace Talmud.BlemishedPushedFromAltar
open Catalog

def paragraph8 : List String := ["ואלו", "שלא", "היו", "פסולן", "בקדש", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "והאתנן", "והמחיר", "והכלאים", "והטרפה", "והיוצא", "דופן", "ובעלי", "מומין", "ר\"ע", "מכשיר", "בבעלי", "מומין", "רבי", "חנינא", "סגן", "הכהנים", "אומר", "דוחה", "היה", "אבא", "את", "בעלי", "מומין", "מע\"ג", "המזבח"]
def paragraph9 : List String := ["כשם", "שאם", "עלו", "לא", "ירדו", "כך", "אם", "ירדו", "לא", "יעלו", "וכולן", "שעלו", "חיים", "לראש", "המזבח", "ירדו", "עולה", "שעלתה", "חיה", "לראש", "המזבח", "תרד", "שחטה", "בראש", "המזבח", "יפשיט", "וינתחה", "במקומה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev staysUp (blemished lenient : Bool) := !blemished || lenient
abbrev goesUpAgain (cameDown : Bool) := !cameDown

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-segan-hakohanim» then decide ((words.drop 22).take 3 = ["חנינא", "סגן", "הכהנים"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 26).take 6 = ["דוחה", "היה", "אבא", "את", "בעלי", "מומין"]) ∧
    (staysUp true l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-hanina-segan-hakohanim» = true ∧
     (words.drop 34).take 10 = ["כשם", "שאם", "עלו", "לא", "ירדו", "כך", "אם", "ירדו", "לא", "יעלו"]) ∧
    (goesUpAgain d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BlemishedPushedFromAltar
