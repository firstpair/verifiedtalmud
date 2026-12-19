import VerifiedTalmud.Catalog
/-! 68a:1–7. Classifying labors into primary forms and derivatives explains grouping into one liability. Compare Rabbi Yosei bar Avin’s category explanation with the alternative scope comparisons of detached produce and animal food. At tithes the two explanations can diverge. The common three requirements are food, protection and growth from the earth. Add simultaneous harvest and storage only for the field corner. Figs and vegetables illustrate failures of these two added requirements. -/
namespace Talmud.ThreeUsesOfAGreatRule
open Catalog

def paragraph1 : List String := ["אב", "מלאכה", "ומלאכה", "העושה", "מלאכות", "הרבה", "מעין", "מלאכה", "אחת", "אינו", "חייב", "אלא", "חטאת", "אחת:"]
def paragraph2 : List String := ["גמ׳", "מ\"ט", "תנא", "כלל", "גדול", "אילימא", "משום", "דקבעי", "למיתני", "עוד", "כלל", "אחר", "תנא", "כלל", "גדול", "וגבי", "שביעית", "נמי", "משום", "דקבעי", "למיתני", "עוד", "כלל", "אחר", "תנא", "כלל", "גדול", "והא", "גבי", "מעשר", "דקתני", "כלל", "אחר", "ולא", "תני", "כלל", "גדול"]
def paragraph3 : List String := ["א\"ר", "יוסי", "בר", "אבין", "שבת", "ושביעית", "דאית", "בהו", "אבות", "ותולדות", "תנא", "גדול", "מעשר", "דלית", "בה", "אבות", "ותולדות", "לא", "תנא", "כלל", "גדול", "ולבר", "קפרא", "דתני", "כלל", "גדול", "במעשר", "מאי", "אבות", "ומאי", "תולדות", "איכא"]
def paragraph4 : List String := ["אלא", "לאו", "היינו", "טעמא", "גדול", "עונשו", "של", "שבת", "יותר", "משל", "שביעית", "דאילו", "שבת", "איתא", "בין", "בתלוש", "בין", "במחובר", "ואילו", "שביעית", "בתלוש", "ליתא", "במחובר", "איתא", "וגדול", "עונשה", "של", "שביעית", "יותר", "מן", "המעשר", "דאילו", "שביעית", "איתא", "בין", "במאכל", "אדם", "בין", "במאכל", "בהמה", "ואילו", "מעשר", "במאכל", "אדם", "איתא", "במאכל", "בהמה", "ליתא"]
def paragraph5 : List String := ["ולבר", "קפרא", "דתני", "כלל", "גדול", "במעשר", "גדול", "עונשו", "של", "מעשר", "יותר", "משל", "פיאה", "דאילו", "מעשר", "איתא", "בתאנה", "וירק", "ואילו", "פיאה", "ליתא", "בתאנה", "וירק", "דתנן", "כלל", "אמרו", "בפיאה", "כל", "שהוא", "אוכל", "ונשמר", "וגידולו", "מן", "הארץ", "ולקיטתו", "כאחת", "ומכניסו", "לקיום", "חייב", "בפיאה"]
def paragraph6 : List String := ["אוכל", "למעוטי", "ספיחי", "סטיס", "וקוצה", "ונשמר", "למעוטי", "הפקר", "וגידולו", "מן", "הארץ", "למעוטי", "כמיהין", "ופטריות", "ולקיטתו", "כאחת", "למעוטי", "תאנה", "ומכניסו", "לקיום", "למעוטי", "ירק"]
def paragraph7 : List String := ["ואילו", "גבי", "מעשר", "תנן", "כלל", "אמרו", "במעשר", "כל", "שהוא", "אוכל", "ונשמר", "וגידולו", "מן", "הארץ", "חייב", "במעשר", "ואילו", "לקיטתו", "כאחת", "ומכניסו", "לקיום", "לא", "תנן:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def context68ap3 : List String := ["א\"ר", "יוסי", "בר", "אבין", "שבת", "ושביעית", "דאית", "בהו", "אבות", "ותולדות", "תנא", "גדול", "מעשר", "דלית", "בה", "אבות", "ותולדות", "לא", "תנא", "כלל", "גדול", "ולבר", "קפרא", "דתני", "כלל", "גדול", "במעשר", "מאי", "אבות", "ומאי", "תולדות", "איכא"]
def context68ap5 : List String := ["ולבר", "קפרא", "דתני", "כלל", "גדול", "במעשר", "גדול", "עונשו", "של", "מעשר", "יותר", "משל", "פיאה", "דאילו", "מעשר", "איתא", "בתאנה", "וירק", "ואילו", "פיאה", "ליתא", "בתאנה", "וירק", "דתנן", "כלל", "אמרו", "בפיאה", "כל", "שהוא", "אוכל", "ונשמר", "וגידולו", "מן", "הארץ", "ולקיטתו", "כאחת", "ומכניסו", "לקיום", "חייב", "בפיאה"]
def titles (primary broader : Bool) := (primary, broader)
def tithe (food guarded grown : Bool) := food && guarded && grown
def corner (food guarded grown together stored : Bool) :=
  tithe food guarded grown && together && stored
def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((context68ap3.drop 1).take 3 = ["יוסי", "בר", "אבין"]) else
  if p = «bar-kappara» then decide ((context68ap5.drop 0).take 2 = ["ולבר", "קפרא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 6).take 3 = ["מעין", "מלאכה", "אחת"] ∧
     (words.drop 47).take 4 = ["ולא", "תני", "כלל", "גדול"] ∧
     (words.drop 57).take 4 = ["דאית", "בהו", "אבות", "ותולדות"] ∧
     (words.drop 97).take 4 = ["בין", "בתלוש", "בין", "במחובר"] ∧
     (words.drop 117).take 6 = ["בין", "במאכל", "אדם", "בין", "במאכל", "בהמה"]) ∧
    (titles false b = (false, true) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (f g e t s : Bool) :
    (inPassage «bar-kappara» = true ∧
     (words.drop 144).take 5 = ["דאילו", "מעשר", "איתא", "בתאנה", "וירק"] ∧
     (words.drop 185).take 4 = ["ולקיטתו", "כאחת", "למעוטי", "תאנה"] ∧
     (words.drop 189).take 4 = ["ומכניסו", "לקיום", "למעוטי", "ירק"] ∧
     (words.drop 209).take 7 = ["ואילו", "לקיטתו", "כאחת", "ומכניסו", "לקיום", "לא", "תנן:"]) ∧
    (tithe f g e = true ∧ corner f g e t s = false ↔ f = true ∧ g = true ∧ e = true ∧ (t = false ∨ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> cases e <;> cases t <;> cases s <;> decide

end Talmud.ThreeUsesOfAGreatRule
