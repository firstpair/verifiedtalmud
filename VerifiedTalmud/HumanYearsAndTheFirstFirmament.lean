import VerifiedTalmud.Catalog
/-! 94b:1–2. Use the homily’s own units of travel years, without treating the cosmology as a measured distance. Each is one more five-hundred-year interval in the argument preceding the Isaiah citation. -/
namespace Talmud.HumanYearsAndTheFirstFirmament
open Catalog

def paragraph1 : List String := ["בן", "בנו", "של", "נמרוד", "הרשע", "שהמריד", "את", "כל", "העולם", "כולו", "עלי", "במלכותו", "כמה", "שנותיו", "של", "אדם", "שבעים", "שנה", "ואם", "בגבורות", "שמונים", "שנה", "שנאמר", "(תהלים", "צ,", "י)", "ימי", "שנותינו", "בהם", "שבעים", "שנה", "ואם", "בגבורות", "שמונים", "שנה"]
def paragraph2 : List String := ["מן", "הארץ", "עד", "לרקיע", "מהלך", "חמש", "מאות", "שנה", "ועוביו", "של", "רקיע", "מהלך", "ה'", "מאות", "שנה", "ובין", "(כל)", "רקיע", "לרקיע", "מהלך", "ה'", "מאות", "שנה", "וכן", "בין", "כל", "רקיע", "ורקיע", "(ישעיהו", "יד,", "טו)", "אך", "אל", "שאול", "תורד", "אל", "ירכתי", "בור", "תיובתא"]

def words : List String := paragraph1 ++ paragraph2
abbrev distance63 (layers : Nat) := 500*layers
abbrev lifespan63 (strong : Bool) := if strong then 80 else 70

def inPassage (p : Person) : Bool :=
  if p = «nimrod» then decide ((words.drop 3).take 1 = ["נמרוד"]) else
  if p = «isaiah» then decide ((words.drop 63).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «nimrod» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 0).take 5 = ["בן", "בנו", "של", "נמרוד", "הרשע"] ∧
     (words.drop 12).take 10 = ["כמה", "שנותיו", "של", "אדם", "שבעים", "שנה", "ואם", "בגבורות", "שמונים", "שנה"] ∧
     (words.drop 35).take 8 = ["מן", "הארץ", "עד", "לרקיע", "מהלך", "חמש", "מאות", "שנה"]) ∧
    (lifespan63 b < distance63 1) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (n : Nat) :
    (inPassage «nimrod» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 43).take 7 = ["ועוביו", "של", "רקיע", "מהלך", "ה'", "מאות", "שנה"] ∧
     (words.drop 50).take 8 = ["ובין", "(כל)", "רקיע", "לרקיע", "מהלך", "ה'", "מאות", "שנה"]) ∧
    (distance63 (n+2) = distance63 n + 1000) := by
  refine ⟨by decide, ?_⟩
  unfold distance63
  omega

end Talmud.HumanYearsAndTheFirstFirmament
