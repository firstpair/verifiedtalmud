import VerifiedTalmud.Catalog
/-! 21b:4–5. Count the prohibition of diverse kinds in a vineyard as one of the eight listed for a single furrow. The flags mark Rabbi Akiva’s view, maintaining and sowing. Reish Lakish says he would have assigned the Mishnah to this view. -/
namespace Talmud.EightProhibitionsCovering
open Catalog

def paragraph4 : List String := ["יש", "חורש", "תלם", "וכו':", "א\"ר", "ינאי", "בחבורה", "נמנו", "וגמרו", "החופה", "בכלאים", "לוקה", "אמר", "להן", "רבי", "יוחנן", "לאו", "משנתנו", "היא", "זו", "יש", "חורש", "תלם", "אחד", "וחייב", "עליו", "משום", "שמונה", "לאוין", "החורש", "בשור", "ובחמור", "והן", "מוקדשין", "וכלאים", "בכרם", "האי", "חורש", "דמחייב", "משום", "כלאים", "היכי", "משכחת", "לה", "לאו", "דמיכסי", "בהדיה", "דאזיל"]
def paragraph5 : List String := ["א\"ל", "אי", "לאו", "דדלאי", "לך", "חספא", "מי", "משכחת", "מרגניתא", "תותה", "אמר", "ליה", "ריש", "לקיש", "לר'", "יוחנן", "אי", "לאו", "דקילסך", "גברא", "רבה", "הוה", "אמינא", "מתני'", "מני", "רבי", "עקיבא", "היא", "דאמר", "המקיים", "כלאים", "לוקה"]

def words : List String := paragraph4 ++ paragraph5
abbrev lashed (akiva maintains sows : Bool) := sows || (akiva && maintains)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 5).take 1 = ["ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 60).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-akiva» then decide ((words.drop 73).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 3 = ["משום", "שמונה", "לאוין"]) ∧
    (a + b = 8 → b = 1 → a = 7) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 73).take 7 = ["רבי", "עקיבא", "היא", "דאמר", "המקיים", "כלאים", "לוקה"]) ∧
    (lashed k true false = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.EightProhibitionsCovering
