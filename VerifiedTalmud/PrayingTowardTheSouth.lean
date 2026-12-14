import VerifiedTalmud.Catalog
/-! 25b:9–10. 0 is no change, 1 south, 2 south turned slightly west. Babylonia lies north of the Land, so they face south; since Rabbi Yehoshua ben Levi places the Presence in the west, they turn a little toward it. Rabbi Ḥanina, speaking to Rav Ashi, is not named: the catalog’s Rabbi Ḥanina is the earlier Amora and this is not settled. The owner of the mustard may answer that the bees eat his mustard, so on Rabbi Yosei’s view he need not distance it. -/
namespace Talmud.PrayingTowardTheSouth
open Catalog

def paragraph9 : List String := ["והא", "רבי", "יהושע", "בן", "לוי", "אמר", "שכינה", "במערב", "דמצדד", "אצדודי", "אמר", "ליה", "רבי", "חנינא", "לרב", "אשי", "כגון", "אתון", "דיתביתו", "בצפונה", "דא\"י", "אדרימו", "אדרומי", "ומנא", "לן", "דבבל", "לצפונה", "דארץ", "ישראל", "קיימא", "דכתיב", "(ירמיהו", "א,", "יד)", "מצפון", "תפתח", "הרעה", "על", "כל", "יושבי", "הארץ:"]
def paragraph10 : List String := ["מרחיקין", "את", "המשרה", "מן", "הירק", "וכו':", "תנא", "רבי", "יוסי", "מתיר", "בחרדל", "שיכול", "לומר", "לו", "עד", "שאתה", "אומר", "לי", "הרחק", "חרדלך", "מן", "דבוריי", "הרחק", "דבורך", "מן", "חרדליי", "שבאות", "ואוכלות", "לגלוגי", "חרדליי:"]

def words : List String := paragraph9 ++ paragraph10
abbrev prayerFacing (northOfLand presenceWest : Bool) : Nat := if northOfLand then (if presenceWest then 2 else 1) else 0
abbrev mustDistance (yose mustard : Bool) : Bool := !(yose && mustard)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rav-ashi» then decide ((words.drop 14).take 2 = ["לרב", "אשי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 48).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 21).take 2 = ["אדרימו", "אדרומי"]) ∧
    (prayerFacing true true = 2 ∧ prayerFacing true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 48).take 4 = ["רבי", "יוסי", "מתיר", "בחרדל"]) ∧
    (mustDistance true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PrayingTowardTheSouth
