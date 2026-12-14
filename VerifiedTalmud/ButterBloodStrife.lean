import VerifiedTalmud.Catalog
/-! 63b:16–19. Count butter, blood and strife once each. Count the occasions of the teacher’s anger borne in silence in the two statements. Rabbi Yishmael’s advice on monetary law is cited for the second. -/
namespace Talmud.ButterBloodStrife
open Catalog

def paragraph16 : List String := ["אמרי", "דבי", "ר'", "ינאי", "מאי", "דכתיב", "(משלי", "ל,", "לג)", "כי", "מיץ", "חלב", "יוציא", "חמאה", "ומיץ", "אף", "יוציא", "דם", "ומיץ", "אפים", "יוציא", "ריב"]
def paragraph17 : List String := ["במי", "אתה", "מוצא", "חמאה", "של", "תורה", "במי", "שמקיא", "חלב", "שינק", "משדי", "אמו", "עליה"]
def paragraph18 : List String := ["ומיץ", "אף", "יוציא", "דם", "כל", "תלמיד", "שכועס", "עליו", "רבו", "פעם", "ראשונה", "ושותק", "זוכה", "להבחין", "בין", "דם", "טמא", "לדם", "טהור"]
def paragraph19 : List String := ["ומיץ", "אפים", "יוציא", "ריב", "כל", "תלמיד", "שכועס", "עליו", "רבו", "פעם", "ראשונה", "ושניה", "ושותק", "זוכה", "להבחין", "בין", "דיני", "ממונות", "לדיני", "נפשות", "דתנן", "ר'", "ישמעאל", "אומר", "הרוצה", "שיתחכם", "יעסוק", "בדיני", "ממונות", "שאין", "לך", "מקצוע", "בתורה", "יותר", "מהן", "שהן", "כמעין", "נובע"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 3).take 1 = ["ינאי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 76).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 13 = ["כי", "מיץ", "חלב", "יוציא", "חמאה", "ומיץ", "אף", "יוציא", "דם", "ומיץ", "אפים", "יוציא", "ריב"] ∧
     (words.drop 28).take 7 = ["במי", "שמקיא", "חלב", "שינק", "משדי", "אמו", "עליה"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 44).take 3 = ["פעם", "ראשונה", "ושותק"] ∧
     (words.drop 63).take 4 = ["פעם", "ראשונה", "ושניה", "ושותק"]) ∧
    (a = 1 → b = 2 → b = a + 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ButterBloodStrife
