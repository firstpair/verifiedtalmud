import VerifiedTalmud.Catalog
/-! 86b:3, 86b:7–8. Use Rav Pappa’s examples of further humiliation after partial exposure or by a river. Model the contrast with public humiliation by a positive increment to an already positive baseline, without fixing a tariff. In Rav Zevid’s account of Rabbi Abba bar Memel’s question, the child may feel shame as Rav Pappa explains. Where the two tests agree, including the proposed case of no further degradation, either theory fits. -/
namespace Talmud.PublicDegradationAndFeltShame
open Catalog

def paragraph3 : List String := ["גמ׳", "ת\"ר", "ביישו", "ערום", "חייב", "ואינו", "דומה", "ביישו", "ערום", "לביישו", "לבוש", "ביישו", "בבית", "המרחץ", "חייב", "ואינו", "דומה", "ביישו", "בבית", "המרחץ", "לביישו", "בשוק"]
def paragraph7 : List String := ["ת\"ש", "ר\"מ", "אומר", "חרש", "וקטן", "יש", "להן", "בושת", "שוטה", "אין", "לו", "בושת", "אא\"ב", "משום", "זילותא", "היינו", "דקתני", "קטן", "אלא", "אי", "אמרת", "משום", "כיסופא", "קטן", "בר", "בושת", "הוא"]
def paragraph8 : List String := ["אלא", "מאי", "משום", "זילותא", "אפילו", "שוטה", "נמי", "אמרי", "שוטה", "אין", "לך", "בושת", "גדולה", "מזו"]
def context86bp4 : List String := ["אמר", "מר", "ביישו", "ערום", "חייב", "ערום", "בר", "בושת", "הוא", "אמר", "רב", "פפא", "מאי", "ערום", "דאתא", "זיקא", "כרכינהו", "למאניה", "ואתא", "הוא", "דלינהו", "טפי", "וביישיה"]
def context86bp6 : List String := ["בעי", "ר'", "אבא", "בר", "ממל", "ביישו", "ישן", "ומת", "מהו", "מאי", "קמבעיא", "ליה", "אמר", "רב", "זביד", "הכי", "קמבעיא", "ליה", "משום", "כיסופא", "הוא", "והא", "מית", "ליה", "ולית", "ליה", "כיסופא", "או", "דלמא", "משום", "זילותא", "הוא", "והא", "אוזליה"]
def context86bp5 : List String := ["ביישו", "בבית", "המרחץ", "חייב", "בית", "המרחץ", "בר", "בושת", "הוא", "אמר", "רב", "פפא", "שביישו", "על", "גב", "הנהר"]
def context86bp9 : List String := ["מכל", "מקום", "ניפשוט", "מינה", "דמשום", "זילותא", "הוא", "דאי", "משום", "כיסופא", "קטן", "בר", "כיסופא", "הוא", "כדאמר", "רב", "פפא", "דמיכלמו", "ליה", "ומיכלם", "הכא", "נמי", "דמיכלמו", "ליה", "ומיכלם"]
def words : List String := paragraph3 ++ paragraph7 ++ paragraph8

def assess (baseline increment : Nat) := baseline + increment
def eligible (subjective felt additional : Bool) := if subjective then felt else additional

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context86bp4.drop 9).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context86bp6.drop 2).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rav-zevid» then decide ((context86bp6.drop 12).take 3 = ["אמר", "רב", "זביד"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 2 = ["ר\"מ", "אומר"]) else
  false

theorem degree (base delta : Nat) :
    (inPassage «rav-pappa» = true ∧
     (context86bp5.drop 12).take 4 = ["שביישו", "על", "גב", "הנהר"] ∧
     (words.drop 2).take 9 = ["ביישו", "ערום", "חייב", "ואינו", "דומה", "ביישו", "ערום", "לביישו", "לבוש"] ∧
     (words.drop 11).take 4 = ["ביישו", "בבית", "המרחץ", "חייב"]) ∧
    (0 < base → 0 < delta → 0 < assess base 0 ∧ assess base 0 < assess base delta) := by
  refine ⟨by decide, ?_⟩
  unfold assess
  omega

theorem child (felt added : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-zevid» = true ∧
     (context86bp9.drop 17).take 3 = ["דמיכלמו", "ליה", "ומיכלם"] ∧
     (words.drop 25).take 9 = ["חרש", "וקטן", "יש", "להן", "בושת", "שוטה", "אין", "לו", "בושת"] ∧
     (words.drop 57).take 6 = ["שוטה", "אין", "לך", "בושת", "גדולה", "מזו"]) ∧
    ((eligible true felt added ≠ eligible false felt added ↔ felt ≠ added) ∧ eligible true true true = eligible false true true) := by
  refine ⟨by decide, ?_⟩
  cases felt <;> cases added <;> decide

end Talmud.PublicDegradationAndFeltShame
