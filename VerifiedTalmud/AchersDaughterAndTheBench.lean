import VerifiedTalmud.Catalog
/-! 15b:5. The first flag marks remembering his Torah, the second remembering his deeds; she asks that only the first count. Aḥer is Elisha ben Avuya and Rabbi is Rabbi Yehuda HaNasi. A fortiori: if God guards the honor of those who disgrace the Torah, all the more so of those who take pride in it; the model ranks the second above the first. -/
namespace Talmud.AchersDaughterAndTheBench
open Catalog

def words : List String := ["בתו", "של", "אחר", "אתיא", "לקמיה", "דרבי", "אמרה", "ליה", "רבי", "פרנסני", "אמר", "לה", "בת", "מי", "את", "אמרה", "לו", "בתו", "של", "אחר", "אני", "אמר", "לה", "עדיין", "יש", "מזרעו", "בעולם", "והא", "כתיב", "(איוב", "יח,", "יט)", "לא", "נין", "לו", "ולא", "נכד", "בעמו", "ואין", "שריד", "במגוריו", "אמרה", "לו", "זכור", "לתורתו", "ואל", "תזכור", "מעשיו", "מיד", "ירדה", "אש", "וסכסכה", "ספסלו", "של", "רבי", "בכה", "ואמר", "רבי", "ומה", "למתגנין", "בה", "כך", "למשתבחין", "בה", "על", "אחת", "כמה", "וכמה"]

abbrev sustainHer (rememberTorah rememberDeeds : Bool) := rememberTorah && !rememberDeeds
abbrev protectedHonor (praisesTorah disgracesTorah : Bool) : Nat := if praisesTorah then 2 else if disgracesTorah then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 2 = ["לקמיה", "דרבי"]) else
  if p = «elisha-ben-abuya» then decide ((words.drop 0).take 3 = ["בתו", "של", "אחר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     (words.drop 43).take 5 = ["זכור", "לתורתו", "ואל", "תזכור", "מעשיו"]) ∧
    (sustainHer true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «elisha-ben-abuya» = true ∧
     (words.drop 58).take 10 = ["ומה", "למתגנין", "בה", "כך", "למשתבחין", "בה", "על", "אחת", "כמה", "וכמה"]) ∧
    (protectedHonor false true < protectedHonor true false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AchersDaughterAndTheBench
