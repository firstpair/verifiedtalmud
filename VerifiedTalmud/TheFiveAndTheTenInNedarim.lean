import VerifiedTalmud.Catalog
/-! 32b:2–5. Rami bar Abba gives the counts in Nedarim 32b:1. Count the two pairs and one further member from the next paragraph. The next interpretation compares the body with a small city. The two further pairs are hands and feet. The mouth adds one. Compare the three words about repentance and good deeds in the rescue of the city with the interpretation of wisdom in the next verse. -/
namespace Talmud.TheFiveAndTheTenInNedarim
open Catalog

def paragraph2 : List String := ["אלו", "הן", "שתי", "עינים", "ושתי", "אזניים", "וראש", "הגוייה"]
def paragraph3 : List String := ["ואמר", "רמי", "בר", "אבא", "מאי", "דכתיב", "עיר", "קטנה", "ואנשים", "וגו'", "(קהלת", "ט,", "יד)", "עיר", "קטנה", "זה", "הגוף", "ואנשים", "בה", "מעט", "אלו", "איברים", "ובא", "אליה", "מלך", "גדול", "וסבב", "אותה", "זה", "יצר", "הרע", "ובנה", "עליה", "מצודים", "וחרמים", "אלו", "עוונות"]
def paragraph4 : List String := ["ומצא", "בה", "איש", "מסכן", "וחכם", "זה", "יצר", "טוב", "ומלט", "הוא", "את", "העיר", "בחכמתו", "זו", "תשובה", "ומעשים", "טובים", "ואדם", "לא", "זכר", "את", "האיש", "המסכן", "ההוא", "דבשעת", "יצר", "הרע", "לית", "דמדכר", "ליה", "ליצר", "טוב"]
def paragraph5 : List String := ["החכמה", "תעוז", "לחכם", "מעשרה", "שליטים", "(קהלת", "ז,", "יט)", "החכמה", "תעוז", "לחכם", "זו", "תשובה", "ומעשים", "טובים", "מעשרה", "שליטים", "שתי", "עיניים", "ושתי", "אזניים", "ושתי", "ידיים", "ושתי", "רגליים", "וראש", "הגוייה", "ופה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
def context32bp1 : List String := ["השטן", "בחושבניה", "תלת", "מאה", "ושיתין", "וארבעה", "ואמר", "רמי", "בר", "אבא", "כתיב", "אברם,", "וכתיב", "אברהם", "בתחילה", "המליכו", "הקב\"ה", "על", "מאתיים", "וארבעים", "ושלושה", "איברים", "ולבסוף", "המליכו", "על", "מאתיים", "וארבעים", "ושמונה", "איברים"]
abbrev addition1918 := [2,2,1]
abbrev ten1918 := [2,2,2,2,1,1]
abbrev good1918 := (paragraph5.drop 12).take 3
def inPassage (p : Person) : Bool :=
  if p = «rami-b-abba» then decide ((context32bp1.drop 7).take 3 = ["רמי", "בר", "אבא"]) else
  if p = «abraham» then decide ((context32bp1.drop 13).take 1 = ["אברהם"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-abba» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 2).take 6 = ["שתי", "עינים", "ושתי", "אזניים", "וראש", "הגוייה"] ∧
     (words.drop 9).take 3 = ["רמי", "בר", "אבא"] ∧
     (words.drop 21).take 4 = ["עיר", "קטנה", "זה", "הגוף"]) ∧
    ((context32bp1.drop 18).take 3 = ["מאתיים","וארבעים","ושלושה"] ∧ (context32bp1.drop 25).take 3 = ["מאתיים","וארבעים","ושמונה"] ∧ 243 + addition1918.sum = 248) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rami-b-abba» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 53).take 9 = ["ומלט", "הוא", "את", "העיר", "בחכמתו", "זו", "תשובה", "ומעשים", "טובים"] ∧
     (words.drop 92).take 13 = ["מעשרה", "שליטים", "שתי", "עיניים", "ושתי", "אזניים", "ושתי", "ידיים", "ושתי", "רגליים", "וראש", "הגוייה", "ופה"]) ∧
    (ten1918.sum = 10 ∧ ten1918.sum = addition1918.sum + 2 + 2 + 1 ∧ good1918 = ["תשובה","ומעשים","טובים"] ∧ (paragraph4.drop 14).take 3 = good1918) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFiveAndTheTenInNedarim
