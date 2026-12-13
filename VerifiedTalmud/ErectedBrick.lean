import VerifiedTalmud.Catalog
/-! 46a:20. The ruling transmitted by Rav Yehuda and the unresolved extension to an egg. -/
namespace Talmud.ErectedBrick
open Catalog

def words : List String := ["כי", "הא", "דאמר", "רב", "יהודה", "אמר", "שמואל", "ישראל", "שזקף", "לבינה", "להשתחוות", "לה", "ובא", "עובד", "כוכבים", "והשתחוה", "לה", "אסורה", "וקא", "מיבעיא", "ליה", "לבינה", "הוא", "דמינכרא", "זקיפתה", "אבל", "ביצה", "לא", "או", "דלמא", "לא", "שנא", "תיקו:"]

def ruling (reporter author : Person) := if reporter = «rav-yehudah-b-yechezkel» ∧ author = «shmuel-(amora)» then
    (words.drop 7).take 11 else []
theorem object : (ruling «rav-yehudah-b-yechezkel» «shmuel-(amora)»).take 3 = ["ישראל","שזקף","לבינה"] ∧
    (ruling «rav-yehudah-b-yechezkel» «shmuel-(amora)»).getLast? = some "אסורה" := by decide
theorem distinction : (ruling «rav-yehudah-b-yechezkel» «shmuel-(amora)»).contains "ביצה" = false ∧
    words.drop 25 = ["אבל","ביצה","לא","או","דלמא","לא","שנא","תיקו:"] := by decide

end Talmud.ErectedBrick
