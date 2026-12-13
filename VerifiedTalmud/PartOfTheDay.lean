import VerifiedTalmud.Catalog
/-! 12a:7. TEXT The Patriarch’s answer on behalf of Ben Beteira. -/
namespace Talmud.PartOfTheDay
open Catalog

def words : List String := ["ועוד", "השיב", "רבי", "תחת", "בן", "בתירא", "לדברי", "רבי", "יהושע", "לא", "אם", "אמרת", "בשלשה", "עשר", "שאין", "מקצתו", "ראוי", "תאמר", "בארבעה", "עשר", "שמקצתו", "ראוי"]

def reply (p q : Person) := p = «rabi» ∧ q = «rabbi-yehoshua-b-hananyah» ∧ words[2]? = some "רבי" ∧ words[8]? = some "יהושע"

theorem dates : reply «rabi» «rabbi-yehoshua-b-hananyah» ∧ (words.drop 12).take 2 = ["בשלשה","עשר"] ∧
    (words.drop 18).take 2 = ["בארבעה","עשר"] ∧ words[16]? = words[21]? := by unfold reply; decide

theorem contrast : reply «rabi» «rabbi-yehoshua-b-hananyah» ∧ (words.drop 14).take 3 = ["שאין","מקצתו","ראוי"] ∧
    words.drop 20 = ["שמקצתו","ראוי"] := by unfold reply; decide

end Talmud.PartOfTheDay
