import VerifiedTalmud.Catalog
/-! 89a:1–2. The repeated opening introduces four challenges about rest, dealings, parents and interpersonal wrongdoing. The page begins with the end of an earlier challenge. The word for gifts occurs in the psalm and again in its explanation, which makes the angels’ description of Moses as human the reason for his reward. -/
namespace Talmud.TheAngelsAndTheHumanCommandments
open Catalog

def paragraph1 : List String := ["עבודת", "גלולים", "שוב", "מה", "כתיב", "בה", "זכור", "את", "יום", "השבת", "לקדשו", "כלום", "אתם", "עושים", "מלאכה", "שאתם", "צריכין", "שבות", "שוב", "מה", "כתיב", "בה", "לא", "תשא", "משא", "ומתן", "יש", "ביניכם", "שוב", "מה", "כתיב", "בה", "כבד", "את", "אביך", "ואת", "אמך", "אב", "ואם", "יש", "לכם", "שוב", "מה", "כתיב", "בה", "לא", "תרצח", "לא", "תנאף", "לא", "תגנוב", "קנאה", "יש", "ביניכם", "יצר", "הרע", "יש", "ביניכם", "מיד", "הודו", "לו", "להקב\"ה", "שנאמר", "(תהלים", "ח,", "י)", "ה'", "אדונינו", "מה", "אדיר", "שמך", "וגו'", "ואילו", "תנה", "הודך", "על", "השמים", "לא", "כתיב"]
def paragraph2 : List String := ["מיד", "כל", "אחד", "ואחד", "נעשה", "לו", "אוהב", "ומסר", "לו", "דבר", "שנאמר", "(תהלים", "סח,", "יט)", "עלית", "למרום", "שבית", "שבי", "לקחת", "מתנות", "באדם", "בשכר", "שקראוך", "אדם", "לקחת", "מתנות", "אף", "מלאך", "המות", "מסר", "לו", "דבר", "שנאמר", "(במדבר", "יז,", "יב)", "ויתן", "את", "הקטורת", "ויכפר", "על", "העם", "ואומר", "ויעמוד", "בין", "המתים", "ובין", "החיים", "וגו'", "אי", "לאו", "דאמר", "ליה", "מי", "הוה", "ידע:"]

def words : List String := paragraph1 ++ paragraph2
abbrev questions249 := paragraph1.filter (fun w => w == "שוב")
abbrev gifts249 := paragraph2.filter (fun w => w == "מתנות")

theorem textualCase  :
    ((words.drop 2).take 9 = ["שוב", "מה", "כתיב", "בה", "זכור", "את", "יום", "השבת", "לקדשו"] ∧
     (words.drop 32).take 5 = ["כבד", "את", "אביך", "ואת", "אמך"] ∧
     (words.drop 51).take 3 = ["קנאה", "יש", "ביניכם"]) ∧
    (questions249.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 97).take 3 = ["לקחת", "מתנות", "באדם"] ∧
     (words.drop 100).take 5 = ["בשכר", "שקראוך", "אדם", "לקחת", "מתנות"]) ∧
    (gifts249 = ["מתנות","מתנות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAngelsAndTheHumanCommandments
