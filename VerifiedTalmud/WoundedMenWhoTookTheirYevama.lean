import VerifiedTalmud.Catalog
/-! 20b:4–5. The first flag marks a view that only ḥalitza applies by Torah law, the second intercourse. The baraita says intercourse acquires her, which a view that only ḥalitza applies cannot explain: that is Rava’s objection. The first flag marks a man with crushed testicles or the like, the second the marriage. Although the act took effect, it is forbidden to maintain the marriage because of Deuteronomy 23:2. -/
namespace Talmud.WoundedMenWhoTookTheirYevama
open Catalog

def paragraph4 : List String := ["מתיב", "רבא", "פצוע", "דכא", "וכרות", "שפכה", "סריס", "אדם", "והזקן", "או", "חולצין", "או", "מייבמין", "כיצד", "מתו", "ולהם", "אחים", "ולהם", "נשים", "ועמדו", "אחין", "ועשו", "מאמר", "בנשותיהן", "ונתנו", "גט", "וחלצו", "מה", "שעשו", "עשו", "ואם", "בעלו", "קנו"]
def paragraph5 : List String := ["מתו", "אחים", "ועמדו", "הם", "ועשו", "מאמר", "בנשותיהן", "ונתנו", "גט", "או", "שחלצו", "מה", "שעשו", "עשו", "ואם", "בעלו", "קנו", "ואסור", "לקיימן", "משום", "שנאמר", "(דברים", "כג,", "ב)", "לא", "יבא", "פצוע", "דכא", "ואי", "סלקא", "דעתך", "חייבי", "לאוין", "מדאורייתא", "לחליצה", "רמיא", "לייבום", "לא", "רמיא", "אם", "בעלו", "אמאי", "קנו"]

def words : List String := paragraph4 ++ paragraph5
abbrev bindsByIntercourse (onlyHalitza intercourse : Bool) : Bool := intercourse && !onlyHalitza
abbrev mayStayMarried (wounded married : Bool) : Bool := married && !wounded

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מתיב", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 30).take 3 = ["ואם", "בעלו", "קנו"]) ∧
    (bindsByIntercourse false i = i ∧ bindsByIntercourse true i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 50).take 2 = ["ואסור", "לקיימן"]) ∧
    (mayStayMarried true m = false ∧ mayStayMarried false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WoundedMenWhoTookTheirYevama
