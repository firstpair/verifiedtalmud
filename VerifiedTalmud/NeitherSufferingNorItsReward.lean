import VerifiedTalmud.Catalog
/-! 5b:14–16. Much or little, the merit is equal provided his heart is directed to Heaven. The printed Hebrew reads “Rabbi Eliezer”; the English and the context give Rabbi Elazar, Rabbi Yoḥanan’s student. He welcomes neither the suffering nor its reward, so he does not accept the exchange, and Rabbi Yoḥanan raises him up. -/
namespace Talmud.NeitherSufferingNorItsReward
open Catalog

def paragraph14 : List String := ["רבי", "אליעזר", "חלש", "על", "לגביה", "רבי", "יוחנן", "חזא", "דהוה", "קא", "גני", "בבית", "אפל", "גלייה", "לדרעיה", "ונפל", "נהורא", "חזייה", "דהוה", "קא", "בכי", "ר'", "אליעזר", "א\"ל", "אמאי", "קא", "בכית", "אי", "משום", "תורה", "דלא", "אפשת", "שנינו", "אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "לבו", "לשמים", "ואי", "משום", "מזוני", "לא", "כל", "אדם", "זוכה", "לשתי", "שלחנות", "ואי", "משום", "בני", "דין", "גרמא", "דעשיראה", "ביר"]
def paragraph15 : List String := ["א\"ל", "להאי", "שופרא", "דבלי", "בעפרא", "קא", "בכינא", "א\"ל", "על", "דא", "ודאי", "קא", "בכית", "ובכו", "תרוייהו"]
def paragraph16 : List String := ["אדהכי", "והכי", "א\"ל", "חביבין", "עליך", "יסורין", "א\"ל", "לא", "הן", "ולא", "שכרן", "א\"ל", "הב", "לי", "ידך", "יהב", "ליה", "ידיה", "ואוקמיה."]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev equalMerit (studiedMuch heartToHeaven : Bool) := heartToHeaven
abbrev welcomesSuffering (wantsSuffering wantsReward : Bool) := wantsSuffering && wantsReward

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אליעזר"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 8 = ["אחד", "המרבה", "ואחד", "הממעיט", "ובלבד", "שיכוין", "לבו", "לשמים"]) ∧
    (equalMerit m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 79).take 4 = ["לא", "הן", "ולא", "שכרן"]) ∧
    (welcomesSuffering false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.NeitherSufferingNorItsReward
