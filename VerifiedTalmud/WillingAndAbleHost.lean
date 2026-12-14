import VerifiedTalmud.Catalog
/-! 7b:4–6. The guest, Rabbi Pinḥas ben Yair in the surrounding story, is not named in these lines. He says he has not vowed off benefit from Israel. Some want to give and lack the means; some have the means and do not want to. Rabbi both wants and has. -/
namespace Talmud.WillingAndAbleHost
open Catalog

def paragraph4 : List String := ["שמע", "רבי", "נפק", "לאפיה", "אמר", "ליה", "רצונך", "סעוד", "אצלי", "אמר", "לו", "הן", "צהבו", "פניו", "של", "רבי"]
def paragraph5 : List String := ["אמר", "לו", "כמדומה", "אתה", "שמודר", "הנאה", "מישראל", "אני", "ישראל", "קדושים", "הן", "יש", "רוצה", "ואין", "לו", "ויש", "שיש", "לו", "ואינו", "רוצה", "וכתיב", "(משלי", "כג,", "ו)", "אל", "תלחם", "[את]", "לחם", "רע", "עין", "ואל", "תתאו", "למטעמותיו", "כי", "כמו", "שער", "בנפשו", "כן", "הוא", "אכול", "ושתה", "יאמר", "לך", "ולבו", "בל", "עמך", "ואתה", "רוצה", "ויש", "לך"]
def paragraph6 : List String := ["מיהא", "השתא", "מסרהיבנא", "דבמלתא", "דמצוה", "קא", "טרחנא", "כי", "הדרנא", "אתינא", "עיילנא", "לגבך"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev accepts (fitHost vowedOff : Bool) := fitHost && !vowedOff
abbrev worthyHost (wants has : Bool) := wants && has

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 13).take 3 = ["פניו", "של", "רבי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 6 = ["רצונך", "סעוד", "אצלי", "אמר", "לו", "הן"]) ∧
    (accepts true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (w h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 27).take 9 = ["יש", "רוצה", "ואין", "לו", "ויש", "שיש", "לו", "ואינו", "רוצה"]) ∧
    (worthyHost w h = true ↔ (w = true ∧ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases h <;> decide

end Talmud.WillingAndAbleHost
