import VerifiedTalmud.Catalog
/-! 92b:1–2. In this account wings answer the danger below, and renewed strength answers the question of exhaustion. Test the two concerns separately. The school’s reply treats the vision as a parable. Even supposing subsequent death within the story, a historical counterexample would require a literal reading. -/
namespace Talmud.RenewalAndTheParableOfDryBones
open Catalog

def paragraph1 : List String := ["ואם", "תאמר", "אותן", "שנים", "שעתיד", "הקב\"ה", "לחדש", "בהן", "את", "עולמו", "שנאמר", "(ישעיהו", "ב,", "יא)", "ונשגב", "ה'", "לבדו", "ביום", "ההוא", "צדיקים", "מה", "הן", "עושין", "הקב\"ה", "עושה", "להם", "כנפים", "כנשרים", "ושטין", "על", "פני", "המים", "שנאמר", "(תהלים", "מו,", "ג)", "על", "כן", "לא", "נירא", "בהמיר", "ארץ", "במוט", "הרים", "בלב", "ימים", "ושמא", "תאמר", "יש", "להם", "צער", "ת\"ל", "(ישעיהו", "מ,", "לא)", "וקווי", "ה'", "יחליפו", "כח", "יעלו", "אבר", "כנשרים", "ירוצו", "ולא", "ייגעו", "ילכו", "ולא", "ייעפו"]
def paragraph2 : List String := ["ונילף", "ממתים", "שהחיה", "יחזקאל", "סבר", "לה", "כמאן", "דאמר", "באמת", "משל", "היה"]

def words : List String := paragraph1 ++ paragraph2
abbrev protected1317 (aboveWater strengthRenewed : Bool) := aboveWater = true ∧ strengthRenewed = true
abbrev counterexample1317 (parable laterDeath : Bool) := parable = false ∧ laterDeath = true

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 71).take 1 = ["יחזקאל"]) else
  false

theorem textualCase (renewed : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 24).take 8 = ["עושה", "להם", "כנפים", "כנשרים", "ושטין", "על", "פני", "המים"] ∧
     (words.drop 55).take 4 = ["וקווי", "ה'", "יחליפו", "כח"]) ∧
    (protected1317 true renewed ↔ renewed = true) := by
  refine ⟨by decide, ?_⟩
  cases renewed <;> decide

theorem consequence (d : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 68).take 4 = ["ונילף", "ממתים", "שהחיה", "יחזקאל"] ∧
     (words.drop 76).take 3 = ["באמת", "משל", "היה"]) ∧
    (¬ counterexample1317 true d ∧ (counterexample1317 false d ↔ d = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RenewalAndTheParableOfDryBones
