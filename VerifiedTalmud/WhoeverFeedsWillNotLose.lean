import VerifiedTalmud.Catalog
/-! 70b:13–16. The flag marks a fire on Shabbat. The Gemara suggests the limit excludes other Shabbat prohibitions. A true flag marks giving to him directly. The teaching permits going through the shopkeeper. -/
namespace Talmud.WhoeverFeedsWillNotLose
open Catalog

def paragraph13 : List String := ["והא", "אמר", "ר'", "אמי", "בדליקה", "התירו", "לומר", "כל", "המכבה", "אינו", "מפסיד", "בדליקה", "למעוטי", "מאי", "לאו", "למעוטי", "כי", "האי", "גוונא", "לא", "למעוטי", "שאר", "איסורים", "דשבת"]
def paragraph14 : List String := ["מתיב", "רבה", "המודר", "הנאה", "מחבירו", "ואין", "לו", "מה", "יאכל", "ילך", "אצל", "חנוני", "הרגיל", "אצלו", "ויאמר", "לו", "איש", "פלוני", "מודר", "הנאה", "ממני", "ואיני", "יודע", "מה", "אעשה", "לו", "הוא", "נותן", "לו", "ובא", "ונוטל", "מזה", "הכי", "הוא", "דשרי", "אבל", "כל", "הזן", "אינו", "מפסיד", "לא"]
def paragraph15 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "כל", "הזן", "אינו", "מפסיד", "דלעלמא", "קאמר", "אבל", "האי", "כיון", "דרגיל", "אצלו", "וקאזיל", "קאמר", "ליה", "כמאן", "דאמר", "ליה", "זיל", "הב", "ליה", "את", "דמי", "קמ\"ל:"]
def paragraph16 : List String := ["גופא", "המודר", "הנאה", "מחבירו", "ואין", "לו", "מה", "יאכל", "הולך", "אצל", "חנוני", "הרגיל", "אצלו", "ואומר", "לו", "איש", "פלוני", "מודר", "הנאה", "ממני", "ואיני", "יודע", "מה", "אעשה", "לו", "הוא", "נותן", "לו", "ובא", "ונוטל", "מזה", "ביתו", "לבנות", "וגדירו", "לגדור", "ושדהו", "לקצור", "הולך", "אצל", "פועלין", "הרגילין", "אצלו", "ואומר", "להן", "איש", "פלוני", "מודר", "הנאה", "ממני", "ואיני", "יודע", "מה", "אעשה", "לו", "הן", "עושין", "עמו", "ובאין", "ונוטלים", "שכרן", "מזה"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev allowed (fire : Bool) := fire
abbrev permittedRoute (direct : Bool) := !direct

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 1 = ["אמי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 4).take 7 = ["בדליקה", "התירו", "לומר", "כל", "המכבה", "אינו", "מפסיד"]) ∧
    (allowed f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 33).take 5 = ["ילך", "אצל", "חנוני", "הרגיל", "אצלו"]) ∧
    (permittedRoute d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WhoeverFeedsWillNotLose
