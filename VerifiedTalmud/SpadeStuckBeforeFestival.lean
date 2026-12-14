import VerifiedTalmud.Catalog
/-! 7b:24. Rabbi Zerika limits the concession, in Rav Yehuda’s name, to a spade already stuck in the ground before the Festival. The answer of Rav Ḥiyya bar Ashi continues in the next paragraph and is not modeled. -/
namespace Talmud.SpadeStuckBeforeFestival
open Catalog

def words : List String := ["ומודים", "שאם", "שחט", "שיחפור", "בדקר", "ויכסה:", "אמר", "רבי", "זריקא", "אמר", "רב", "יהודה", "והוא", "שיש", "לו", "דקר", "נעוץ", "מבעוד", "יום", "והא", "קא", "עביד", "כתישה", "אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב"]

abbrev mayCover (spadeReady : Bool) := spadeReady
abbrev transmits (p : Person) : Option Person := if p = «rabbi-zerika» then some «rav-yehudah-b-yechezkel» else if p = «rav-chiya-b-ashi» then some «rav» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 7).take 2 = ["רבי", "זריקא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 10).take 2 = ["רב", "יהודה"]) else
  if p = «rav-chiya-b-ashi» then decide ((words.drop 24).take 4 = ["רב", "חייא", "בר", "אשי"]) else
  if p = «rav» then decide ((words.drop 9).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 7 = ["והוא", "שיש", "לו", "דקר", "נעוץ", "מבעוד", "יום"]) ∧
    (mayCover s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-chiya-b-ashi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 7 = ["אמר", "רב", "חייא", "בר", "אשי", "אמר", "רב"]) ∧
    (transmits «rabbi-zerika» = some «rav-yehudah-b-yechezkel» ∧ transmits «rav-chiya-b-ashi» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpadeStuckBeforeFestival
