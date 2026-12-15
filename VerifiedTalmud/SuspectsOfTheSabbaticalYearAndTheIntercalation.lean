import VerifiedTalmud.Catalog
/-! 26a:17–19. The first flag marks that the Sages themselves afterwards decided, the second that those who intercalated are suspect. Reish Lakish first compared the case to the three cattle herders whose assessment the Sages relied on; there the Sages decided. The flags are as before. There the Sages were counted and intercalated the year themselves; here a band of wicked men does not count, so without the Sages’ decision the suspects do not intercalate. Reish Lakish is named in the English only; the Hebrew names Rabbi Yoḥanan. -/
namespace Talmud.SuspectsOfTheSabbaticalYearAndTheIntercalation
open Catalog

def paragraph17 : List String := ["אתא", "לקמיה", "דרבי", "יוחנן", "א\"ל", "בני", "אדם", "החשודין", "על", "השביעית", "כשרין", "לעבר", "שנה"]
def paragraph18 : List String := ["הדר", "אמר", "לא", "קשיא", "לי", "מידי", "דהוה", "אשלשה", "רועי", "בקר", "ורבנן", "אחושבנייהו", "סמוך"]
def paragraph19 : List String := ["והדר", "אמר", "לא", "דמי", "התם", "הדור", "אימנו", "רבנן", "ועברוה", "לההוא", "שתא", "הכא", "קשר", "רשעים", "הוא", "וקשר", "רשעים", "אינו", "מן", "המנין", "אמר", "רבי", "יוחנן", "דא", "עקא"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev intercalationValid (rabbisDecided suspects : Bool) : Bool := rabbisDecided || !suspects

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 5 = ["מידי", "דהוה", "אשלשה", "רועי", "בקר"]) ∧
    (intercalationValid true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 41).take 5 = ["וקשר", "רשעים", "אינו", "מן", "המנין"]) ∧
    (intercalationValid r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SuspectsOfTheSabbaticalYearAndTheIntercalation
