import VerifiedTalmud.Catalog
/-! 17a:1–3. The flags mark the presence of mice and of slaves. Shmuel limits the censure to people. Value 1 is ringing the canopy bells, 2 driving away flies and 3 driving away gnats. -/
namespace Talmud.PrivacyBeforeTheLiving
open Catalog

def paragraph1 : List String := ["ומשתין", "מים", "ערום", "לפני", "מטתו", "והמשמש", "מטתו", "בפני", "כל", "חי", "אמר", "ליה", "רב", "יהודה", "לשמואל", "ואפי'", "לפני", "עכברים", "א\"ל", "שיננא", "לא", "אלא", "כגון", "של", "בית", "פלוני", "שמשמשין", "מטותיהן", "בפני", "עבדיהם", "ושפחותיהם"]
def paragraph2 : List String := ["ואינהו", "מאי", "דרוש", "(בראשית", "כב,", "ה)", "שבו", "לכם", "פה", "עם", "החמור", "עם", "הדומה", "לחמור"]
def paragraph3 : List String := ["רבה", "בר", "רב", "הונא", "מקרקש", "זגי", "דכילתא", "אביי", "באלי", "דידבי", "רבא", "באלי", "פרוחי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev condemned (beforeMice beforeSlaves : Bool) := beforeSlaves
abbrev drove (p : Person) : Nat := if p = «rabbah-b-rav-huna» then 1 else if p = «abaye» then 2 else if p = «rava» then 3 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 14).take 1 = ["לשמואל"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 45).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «abaye» then decide ((words.drop 52).take 2 = ["אביי", "באלי"]) else
  if p = «rava» then decide ((words.drop 55).take 2 = ["רבא", "באלי"]) else
  false

theorem textualCase (m s : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 26).take 5 = ["שמשמשין", "מטותיהן", "בפני", "עבדיהם", "ושפחותיהם"]) ∧
    (condemned m s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 49).take 3 = ["מקרקש", "זגי", "דכילתא"] ∧
     (words.drop 53).take 2 = ["באלי", "דידבי"] ∧
     (words.drop 56).take 2 = ["באלי", "פרוחי"]) ∧
    (drove «rabbah-b-rav-huna» ≠ drove «abaye» ∧ drove «abaye» ≠ drove «rava» ∧ drove «rabbah-b-rav-huna» ≠ drove «rava») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PrivacyBeforeTheLiving
