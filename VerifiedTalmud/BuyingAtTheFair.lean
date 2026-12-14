import VerifiedTalmud.Catalog
/-! 13a:6–7. The first flag records that the Rabbis disagree with Rabbi Natan, the second a ruling like those Rabbis. Rabbi Yoḥanan holds they do not disagree. Rav Mesharshiyya son of Rav Idi, who explains this, has no catalog entry; Reish Lakish appears only as an abbreviation. The first flag marks the fair, the second that the purchase rescues the property from them. -/
namespace Talmud.BuyingAtTheFair
open Catalog

def paragraph6 : List String := ["אמר", "רב", "משרשיא", "בריה", "דרב", "אידי", "קסבר", "רשב\"ל", "פליגי", "רבנן", "עליה", "דרבי", "נתן", "ואנא", "דאמרי", "כרבנן", "דפליגי", "עליה", "ור'", "יוחנן", "סבר", "לא", "פליגי"]
def paragraph7 : List String := ["ולא", "פליגי", "והא", "תניא", "הולכין", "ליריד", "של", "עובדי", "כוכבים", "ולוקחין", "מהם", "בהמה", "עבדים", "ושפחות", "בתים", "ושדות", "וכרמים", "וכותב", "ומעלה", "בערכאות", "שלהן", "מפני", "שהוא", "כמציל", "מידם"]

def words : List String := paragraph6 ++ paragraph7
abbrev followsNatan (rabbisDisagree rulesLikeRabbis : Bool) := !(rabbisDisagree && rulesLikeRabbis)
abbrev mayBuy (atIdolFair rescues : Bool) := !atIdolFair || rescues

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 11).take 2 = ["דרבי", "נתן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 4 = ["יוחנן", "סבר", "לא", "פליגי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 5 = ["פליגי", "רבנן", "עליה", "דרבי", "נתן"]) ∧
    (followsNatan false r = true ∧ (followsNatan true r = true ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 44).take 4 = ["מפני", "שהוא", "כמציל", "מידם"]) ∧
    (mayBuy true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BuyingAtTheFair
