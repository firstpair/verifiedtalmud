import VerifiedTalmud.Catalog
/-! 17a:11–12. The first flag marks one who performs the commandments, the second that he does so for their own sake. Rava’s saying reads “to those who do them” as doing them for their own sake. The first flag marks bodily activity (eating, drinking, procreation, trade, rivalry), the second enjoying the radiance of the Divine Presence. In the world to come there is none of the first, and the righteous enjoy the second. -/
namespace Talmud.LivingByWisdomAndTheWorldToCome
open Catalog

def paragraph11 : List String := ["מרגלא", "בפומיה", "דרבא", "תכלית", "חכמה", "תשובה", "ומעשים", "טובים", "שלא", "יהא", "אדם", "קורא", "ושונה", "ובועט", "באביו", "ובאמו", "וברבו", "ובמי", "שהוא", "גדול", "ממנו", "בחכמה", "ובמנין", "שנאמר", "(תהלים", "קיא,", "י)", "ראשית", "חכמה", "יראת", "ה'", "שכל", "טוב", "לכל", "עושיהם", "לעושים", "לא", "נאמר", "אלא", "לעושיהם", "לעושים", "לשמה", "ולא", "לעושים", "שלא", "לשמה", "וכל", "העושה", "שלא", "לשמה", "נוח", "לו", "שלא", "נברא."]
def paragraph12 : List String := ["מרגלא", "בפומיה", "דרב", "[לא", "כעולם", "הזה", "העולם", "הבא]", "העולם", "הבא", "אין", "בו", "לא", "אכילה", "ולא", "שתיה", "ולא", "פריה", "ורביה", "ולא", "משא", "ומתן", "ולא", "קנאה", "ולא", "שנאה", "ולא", "תחרות", "אלא", "צדיקים", "יושבין", "ועטרותיהם", "בראשיהם", "ונהנים", "מזיו", "השכינה", "שנאמר", "(שמות", "כד,", "יא)", "ויחזו", "את", "האלהים", "ויאכלו", "וישתו:"]

def words : List String := paragraph11 ++ paragraph12
abbrev betterNotCreated (performs forItsOwnSake : Bool) := performs && !forItsOwnSake
abbrev worldToComeState (bodilyActivity radiance : Bool) := !bodilyActivity && radiance

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["בפומיה", "דרבא"]) else
  if p = «rav» then decide ((words.drop 55).take 2 = ["בפומיה", "דרב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 46).take 6 = ["וכל", "העושה", "שלא", "לשמה", "נוח", "לו"]) ∧
    (betterNotCreated true false = true ∧ betterNotCreated true true = false ∧ betterNotCreated false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav» = true ∧
     (words.drop 62).take 8 = ["העולם", "הבא", "אין", "בו", "לא", "אכילה", "ולא", "שתיה"]) ∧
    (worldToComeState true r = false ∧ worldToComeState false true = true ∧ worldToComeState false false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LivingByWisdomAndTheWorldToCome
