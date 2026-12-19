import VerifiedTalmud.Catalog
/-! 44a:1–9. The four additional payments and obligation in commandments block the proposed comparisons. After the first reference to children assume adult victims and the forewarned case covered. Repetition supplies the remaining case for the ox’s liability, separate from damage amounts. Restrict the model to the listed cases without the requisite intent. In the immediate dispute Shmuel and Rav agree about the ox being spared. The second coordinate records the disputed ransom under their respective readings. -/
namespace Talmud.AgeAndIntentInTheOxPassages
open Catalog

def paragraph1 : List String := ["שור", "באדם", "שעשה", "בו", "קטנים", "כגדולים", "אינו", "דין", "שחייב", "על", "הקטנים", "כגדולים"]
def paragraph2 : List String := ["לא", "אם", "אמרת", "אדם", "באדם", "שכן", "חייב", "בארבעה", "דברים", "תאמר", "בשור", "שאינו", "חייב", "בד'", "דברים", "ת\"ל", "(שמות", "כא,", "לא)", "או", "בן", "יגח", "או", "בת", "יגח", "לחייב", "על", "הקטנים", "כגדולים"]
def paragraph3 : List String := ["ואין", "לי", "אלא", "במועדין", "בתם", "מנין"]
def paragraph4 : List String := ["דין", "הוא", "הואיל", "וחייב", "באיש", "ואשה", "וחייב", "בבן", "ובת", "מה", "כשחייב", "באיש", "ואשה", "לא", "חלקת", "בו", "בין", "תם", "למועד", "אף", "כשחייב", "בבן", "ובת", "לא", "תחלוק", "בו", "בין", "תם", "למועד"]
def paragraph5 : List String := ["ועוד", "קל", "וחומר", "מה", "איש", "ואשה", "שכן", "הורע", "כחם", "בנזקין", "לא", "חלקת", "בו", "בין", "תם", "למועד", "בן", "ובת", "שיפה", "כחם", "בנזקין", "אינו", "דין", "שלא", "תחלוק", "בהן", "בין", "תם", "למועד"]
def paragraph6 : List String := ["אמרת", "וכי", "דנין", "קל", "מחמור", "להחמיר", "(עליו", "אם", "החמיר", "במועד", "החמור", "תחמיר", "בתם", "הקל"]
def paragraph7 : List String := ["ועוד)", "אם", "אמרת", "באיש", "ואשה", "שכן", "חייבין", "במצות", "תאמר", "בבן", "ובת", "שפטורין", "מן", "המצות"]
def paragraph8 : List String := ["ת\"ל", "או", "בן", "יגח", "או", "בת", "יגח", "נגיחה", "בתם", "נגיחה", "במועד", "נגיחה", "למיתה", "נגיחה", "לנזקין"]
def paragraph9 : List String := ["מתני׳", "שור", "שהיה", "מתחכך", "בכותל", "ונפל", "על", "האדם", "נתכוין", "להרוג", "את", "הבהמה", "והרג", "את", "האדם", "לכנעני", "והרג", "בן", "ישראל", "לנפלים", "והרג", "בן", "קיימא", "פטור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context44ap10 : List String := ["גמ׳", "אמר", "שמואל", "פטור", "ממיתה", "וחייב", "בכופר", "ורב", "אמר", "פטור", "מזה", "ומזה"]
def covered (young warned explicit : Bool) := !young || warned || explicit
def outcome (intended shmuel : Bool) := (intended, intended || shmuel)
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context44ap10.drop 1).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((context44ap10.drop 7).take 2 = ["ורב", "אמר"]) else
  false

theorem textualCase (y w : Bool) :
    ((words.drop 2).take 4 = ["שעשה", "בו", "קטנים", "כגדולים"] ∧
     (words.drop 17).take 4 = ["שכן", "חייב", "בארבעה", "דברים"] ∧
     (words.drop 45).take 2 = ["בתם", "מנין"] ∧
     (words.drop 60).take 6 = ["לא", "חלקת", "בו", "בין", "תם", "למועד"] ∧
     (words.drop 92).take 5 = ["בן", "ובת", "שיפה", "כחם", "בנזקין"] ∧
     (words.drop 107).take 3 = ["דנין", "קל", "מחמור"] ∧
     (words.drop 130).take 3 = ["שפטורין", "מן", "המצות"] ∧
     (words.drop 140).take 4 = ["נגיחה", "בתם", "נגיחה", "במועד"]) ∧
    (covered y w true = true ∧ (covered y w false = false ↔ y = true ∧ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     (words.drop 149).take 4 = ["שור", "שהיה", "מתחכך", "בכותל"] ∧
     (words.drop 156).take 4 = ["נתכוין", "להרוג", "את", "הבהמה"] ∧
     (words.drop 169).take 3 = ["בן", "קיימא", "פטור"]) ∧
    (outcome false s = (false, s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AgeAndIntentInTheOxPassages
