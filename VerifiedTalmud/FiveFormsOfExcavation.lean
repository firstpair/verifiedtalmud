import VerifiedTalmud.Catalog
/-! 50b:4, 50b:11–12, 50b:13–14, 50b:15–16. Assume the public excavation caused the stated outcome. Count depth in handbreadths. Injury has no ten-handbreadth minimum in this mishna. Number the shapes in order from zero. Under Rav’s fumes account the extra length and then the breadth could suggest stopping short of the next case. Each proposed limit would miss a case at depth ten. The final two proposals would stop at the roofed cave or the straight trench. Both shapes added after those cutoffs follow the same depth rule as the original pit. Rav can distinguish injurious from lethal fumes below ten, so the injury case alone cannot establish Shmuel’s additional ground of impact. Exhibit the two different rulings at nine. -/
namespace Talmud.FiveFormsOfExcavation
open Catalog

def paragraph4 : List String := ["מתני׳", "החופר", "בור", "ברה\"ר", "ונפל", "לתוכו", "שור", "או", "חמור", "חייב", "אחד", "החופר", "בור", "שיח", "ומערה", "חריצין", "ונעיצין", "חייב", "א\"כ", "למה", "נאמר", "בור", "מה", "בור", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים", "אף", "כל", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים", "היו", "פחותין", "מעשרה", "טפחים", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "ואם", "הוזק", "בו", "חייב:"]
def paragraph11 : List String := ["והני", "כולהו", "דקתני", "למה", "לי", "צריכא", "דאי", "תנא", "בור", "הוה", "אמינא", "בור", "עשרה", "הוא", "דאית", "ביה", "הבלא", "משום", "דקטין", "וכריכא", "אבל", "שיח", "דאריך", "אימא", "בעשרה", "לית", "ביה", "הבלא"]
def paragraph12 : List String := ["ואי", "תנא", "שיח", "הוה", "אמינא", "שיח", "עשרה", "הוא", "דאית", "ביה", "הבלא", "משום", "דקטין", "אבל", "מערה", "דמרבעא", "אימא", "בעשרה", "לית", "בה", "הבלא"]
def paragraph13 : List String := ["ואי", "תני", "מערה", "הוה", "אמינא", "מערה", "בעשרה", "הוא", "דאית", "בה", "הבלא", "משום", "דמטללא", "אבל", "חריצין", "דלא", "מטללי", "אימא", "בעשרה", "לית", "בהו", "הבלא"]
def paragraph14 : List String := ["ואי", "תנא", "חריצין", "הוה", "אמינא", "חריצין", "עשרה", "הוא", "דאית", "בהו", "הבלא", "משום", "דלית", "בהו", "רויחא", "מלעיל", "טפי", "מתתאי", "אבל", "נעיצין", "דרויחי", "מלעיל", "טפי", "מתתאי", "אימא", "בעשרה", "לית", "בהו", "הבלא", "קמ\"ל:"]
def paragraph15 : List String := ["תנן", "היו", "פחותין", "מעשרה", "טפחים", "ונפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "ואם", "הוזק", "בו", "חייב", "נפל", "לתוכו", "שור", "או", "חמור", "ומת", "פטור", "מ\"ט", "לאו", "משום", "דלית", "ביה", "חבטה"]
def paragraph16 : List String := ["לא", "משום", "דלית", "ביה", "הבלא", "אי", "הכי", "אם", "הוזק", "בו", "חייב", "הא", "לית", "ביה", "הבלא", "אמרי", "אין", "הבלא", "למיתה", "ויש", "הבלא", "לנזקין"]
def context50bp5 : List String := ["גמ׳", "אמר", "רב", "בור", "שחייבה", "עליו", "תורה", "להבלו", "ולא", "לחבטו", "אלמא", "קסבר", "חבטה", "קרקע", "עולם", "הוא", "דמזקא", "ליה"]
def context50bp6 : List String := ["ושמואל", "אמר", "להבלו", "וכ\"ש", "לחבטו", "וא\"ת", "לחבטו", "אמרה", "תורה", "ולא", "להבלו", "התורה", "העידה", "על", "הבור", "ואפילו", "מלא", "ספוגין", "של", "צמר"]
def words : List String := paragraph4 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16

inductive Shape where
  | pit | ditch | cave | trench | widening
  deriving DecidableEq
def liable (_shape : Shape) (depth : Nat) (fatal : Bool) := fatal = false ∨ 10 ≤ depth
def conjecture (lastAccepted shape : Nat) := shape ≤ lastAccepted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context50bp5.drop 1).take 2 = ["אמר", "רב"]) else
  if p = «shmuel-(amora)» then decide ((context50bp6.drop 0).take 3 = ["ושמואל", "אמר", "להבלו"]) else
  false

theorem outcomes (s : Shape) (d : Nat) :
    ((words.drop 22).take 8 = ["מה", "בור", "שיש", "בו", "כדי", "להמית", "עשרה", "טפחים"] ∧
     (words.drop 47).take 6 = ["ומת", "פטור", "ואם", "הוזק", "בו", "חייב:"]) ∧
    ((liable s d false ∧ ¬ liable s d true) ↔ d < 10) := by
  refine ⟨by decide, ?_⟩
  simp [liable]

theorem length :
    (inPassage «rav» = true ∧
     (words.drop 70).take 6 = ["משום", "דקטין", "וכריכא", "אבל", "שיח", "דאריך"] ∧
     (words.drop 92).take 5 = ["משום", "דקטין", "אבל", "מערה", "דמרבעא"]) ∧
    (¬ conjecture 0 1 ∧ liable .ditch 10 true ∧ ¬ conjecture 1 2 ∧ liable .cave 10 true) := by
  refine ⟨by decide, ?_⟩
  simp [conjecture, liable]

theorem opening (d : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 113).take 6 = ["משום", "דמטללא", "אבל", "חריצין", "דלא", "מטללי"] ∧
     (words.drop 142).take 6 = ["אבל", "נעיצין", "דרויחי", "מלעיל", "טפי", "מתתאי"]) ∧
    (¬ conjecture 2 3 ∧ ¬ conjecture 3 4 ∧ (liable .trench d true ↔ liable .pit d true) ∧ (liable .widening d true ↔ liable .pit d true)) := by
  refine ⟨by decide, ?_⟩
  simp [conjecture, liable]

theorem fumes :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 178).take 5 = ["לאו", "משום", "דלית", "ביה", "חבטה"] ∧
     (words.drop 199).take 6 = ["אין", "הבלא", "למיתה", "ויש", "הבלא", "לנזקין"]) ∧
    (liable .pit 9 false ∧ ¬ liable .pit 9 true ∧ liable .pit 10 true) := by
  refine ⟨by decide, ?_⟩
  simp [liable]

end Talmud.FiveFormsOfExcavation
