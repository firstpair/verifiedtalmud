import VerifiedTalmud.Catalog
/-! 72b:2–4. The flag says the transgression is of Shabbat, the number counts distinct acts in one lapse of awareness. On Shabbat one is liable for each labor; the Gemara applies the contrast to idolatry. Rava cites this baraita for his view. Rabbi Ami: one who slaughtered, burned and poured a libation to an idol in one lapse of awareness is liable only once, though there are three acts. -/
namespace Talmud.StricturesOfShabbatAndIdolatry
open Catalog

def paragraph2 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "חומר", "שבת", "משאר", "מצות", "וחומר", "שאר", "מצות", "משבת", "חומר", "שבת", "משאר", "מצות", "שהשבת", "עשה", "שתים", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת", "מה", "שאין", "כן", "בשאר", "מצות", "וחומר", "שאר", "מצות", "משבת", "שבשאר", "מצות", "שגג", "בלא", "מתכוין", "חייב", "מה", "שאין", "כן", "בשבת:"]
def paragraph3 : List String := ["אמר", "מר", "חומר", "שבת", "משאר", "מצות", "שהשבת", "עשה", "שתים", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת", "מה", "שאין", "כן", "בשאר", "מצות", "היכי", "דמי", "אילימא", "דעבד", "קצירה", "וטחינה", "דכוותה", "גבי", "שאר", "מצות", "אכל", "חלב", "ודם", "הכא", "תרתי", "מיחייב", "והכא", "תרתי", "מיחייב", "אלא", "שאר", "מצות", "דלא", "מיחייב", "אלא", "חדא", "היכי", "דמי", "דאכל", "חלב", "וחלב", "דכוותה", "גבי", "שבת", "דעבד", "קצירה", "וקצירה", "הכא", "חדא", "מיחייב", "והכא", "חדא", "מיחייב"]
def paragraph4 : List String := ["לעולם", "דעבד", "קצירה", "וטחינה", "ומאי", "מה", "שאין", "כן", "בשאר", "מצות", "אע\"ז", "וכדרבי", "אמי", "דא\"ר", "אמי", "זיבח", "וקיטר", "וניסך", "בהעלמה", "אחת", "אינו", "חייב", "אלא", "אחת"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sinOfferings (shabbat : Bool) (labors : Nat) : Nat := if shabbat then labors else if labors = 0 then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 4 = ["אמר", "רבא", "מנא", "אמינא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 122).take 2 = ["וכדרבי", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 18).take 10 = ["שהשבת", "עשה", "שתים", "בהעלם", "אחד", "חייב", "על", "כל", "אחת", "ואחת"]) ∧
    (sinOfferings true 2 = 2 ∧ sinOfferings false 2 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 126).take 9 = ["זיבח", "וקיטר", "וניסך", "בהעלמה", "אחת", "אינו", "חייב", "אלא", "אחת"]) ∧
    (sinOfferings false 3 = 1 ∧ sinOfferings true 3 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StricturesOfShabbatAndIdolatry
