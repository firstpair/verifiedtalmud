import VerifiedTalmud.Catalog
/-! 50a:3–4. The flags mark that the lower vessel is covered and that we follow Rabbi Neḥemya. Snake venom floats like a sponge in the strainer, so with the lower vessel covered there is no concern under his view. The flags mark that the water is for the altar and that we follow Rabbi Neḥemya. He permits strained water for an ordinary person, not for the Most High (“offer it now to your governor”). -/
namespace Talmud.StrainerExposureAndTheAltar
open Catalog

def paragraph3 : List String := ["נשפכה", "או", "נתגלתה", "כו':", "ואמאי", "ליעביר", "במסננת", "לימא", "מתני'", "דלא", "כר'", "נחמיה", "דתניא", "מסננת", "יש", "בו", "משום", "גילוי", "אמר", "רבי", "נחמיה", "אימתי", "בזמן", "שהתחתונה", "מגולה", "אבל", "בזמן", "שהתחתונה", "מכוסה", "אע\"פ", "שהעליונה", "מגולה", "אין", "בה", "משום", "גילוי", "מפני", "שארס", "נחש", "דומה", "לספוג", "צף", "ועומד", "במקומו"]
def paragraph4 : List String := ["אפילו", "תימא", "רבי", "נחמיה", "אימר", "דאמר", "ר'", "נחמיה", "להדיוט", "אבל", "לגבוה", "מי", "אמר", "ולית", "ליה", "לרבי", "נחמיה", "(מלאכי", "א,", "ח)", "הקריבהו", "נא", "לפחתך", "הירצך", "או", "הישא", "פניך", "אמר", "ה'", "צבאות:"]

def words : List String := paragraph3 ++ paragraph4
abbrev exposureConcern (lowerCovered nehemyaView : Bool) : Bool := !nehemyaView || !lowerCovered
abbrev usableStrained (forAltar nehemyaView : Bool) : Bool := nehemyaView && !forAltar

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 19).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase (c n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 36).take 8 = ["מפני", "שארס", "נחש", "דומה", "לספוג", "צף", "ועומד", "במקומו"]) ∧
    (exposureConcern c n = false ↔ c = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases n <;> decide

theorem consequence (a n : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 52).take 5 = ["להדיוט", "אבל", "לגבוה", "מי", "אמר"]) ∧
    (usableStrained a n = true ↔ a = false ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases n <;> decide

end Talmud.StrainerExposureAndTheAltar
