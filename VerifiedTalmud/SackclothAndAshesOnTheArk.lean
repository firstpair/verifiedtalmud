import VerifiedTalmud.Catalog
/-! 16a:5–6. As though to say: we are considered like animals before You. Ordinary earth: it shows self-nullification but does not recall the ashes of Isaac. The disputants, Rabbi Levi bar Ḥama (no catalog entry) and Rabbi Ḥanina (ambiguous), are not modeled; Rabbi Yehuda ben Pazi and Reish Lakish speak about the ark in the first paragraph. -/
namespace Talmud.SackclothAndAshesOnTheArk
open Catalog

def paragraph5 : List String := ["ולמה", "מתכסין", "בשקים", "אמר", "ר'", "חייא", "בר", "אבא", "לומר", "הרי", "אנו", "חשובין", "כבהמה", "ולמה", "נותנין", "אפר", "מקלה", "על", "גבי", "תיבה", "אמר", "רבי", "יהודה", "בן", "פזי", "כלומר", "(תהלים", "צא,", "טו)", "עמו", "אנכי", "בצרה", "ריש", "לקיש", "אמר", "(ישעיהו", "סג,", "ט)", "בכל", "צרתם", "לו", "צר", "אמר", "ר'", "זירא", "מריש", "כי", "הוה", "חזינא", "להו", "לרבנן", "דיהבי", "אפר", "מקלה", "על", "גבי", "תיבה", "מזדעזע", "לי", "כוליה", "גופאי"]
def paragraph6 : List String := ["ולמה", "נותנין", "אפר", "בראש", "כל", "אחד", "ואחד", "פליגי", "בה", "ר'", "לוי", "בר", "חמא", "ור'", "חנינא", "חד", "אמר", "הרי", "אנו", "חשובין", "לפניך", "כאפר", "וחד", "אמר", "כדי", "שיזכור", "לנו", "אפרו", "של", "יצחק", "מאי", "בינייהו", "איכא", "בינייהו", "עפר", "סתם"]

def words : List String := paragraph5 ++ paragraph6
abbrev wearsSackcloth (fastDay likeAnimals : Bool) := fastDay && likeAnimals
abbrev dustSuffices (isaacView isDust : Bool) := !(isaacView && isDust)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 5).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 24).take 1 = ["פזי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 32).take 2 = ["ריש", "לקיש"]) else
  if p = «isaac» then decide ((words.drop 90).take 1 = ["יצחק"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 9).take 4 = ["הרי", "אנו", "חשובין", "כבהמה"]) ∧
    (wearsSackcloth true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «isaac» = true ∧
     (words.drop 85).take 12 = ["כדי", "שיזכור", "לנו", "אפרו", "של", "יצחק", "מאי", "בינייהו", "איכא", "בינייהו", "עפר", "סתם"]) ∧
    (dustSuffices true d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.SackclothAndAshesOnTheArk
