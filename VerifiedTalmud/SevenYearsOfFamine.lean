import VerifiedTalmud.Catalog
/-! 5a:9–10. The answer reported from Rabbi Yoḥanan gives the first year to what was in the houses and the second to what was in the fields. Rabbi Yitzḥak, who answers, is left unnamed. Two years of produce, three of animal flesh (clean animals, unclean animals, creeping things) and two of human flesh (their children, their own arms). -/
namespace Talmud.SevenYearsOfFamine
open Catalog

def paragraph9 : List String := ["א\"ל", "רב", "נחמן", "לר'", "יצחק", "מאי", "דכתיב", "(מלכים", "ב", "ח,", "א)", "כי", "קרא", "ה'", "לרעב", "וגם", "בא", "אל", "הארץ", "שבע", "שנים", "בהנך", "שבע", "שנים", "מאי", "אכול"]
def paragraph10 : List String := ["א\"ל", "הכי", "אמר", "רבי", "יוחנן", "שנה", "ראשונה", "אכלו", "מה", "שבבתים", "שניה", "אכלו", "מה", "שבשדות", "שלישית", "בשר", "בהמה", "טהורה", "רביעית", "בשר", "בהמה", "טמאה", "חמישית", "בשר", "שקצים", "ורמשים", "ששית", "בשר", "בניהם", "ובנותיהם", "שביעית", "בשר", "זרועותיהם", "לקיים", "מה", "שנאמר", "(ישעיהו", "ט,", "יט)", "איש", "בשר", "זרועו", "יאכלו"]

def words : List String := paragraph9 ++ paragraph10
abbrev yearsOnFlesh (famineYears yearsOnProduce : Nat) : Nat := famineYears - yearsOnProduce

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 4 = ["הכי", "אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["בהנך", "שבע", "שנים", "מאי", "אכול"]) ∧
    (yearsOnFlesh 7 2 = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p a h : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 8 = ["שלישית", "בשר", "בהמה", "טהורה", "רביעית", "בשר", "בהמה", "טמאה"]) ∧
    (p = 2 → a = 3 → h = 2 → p + a + h = 7) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SevenYearsOfFamine
