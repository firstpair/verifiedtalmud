import VerifiedTalmud.Catalog
/-! 28b:9–11. The first flag says the person is definitely male or female, the second that he is impure. The verse “from male to female you shall send out” speaks only of a definite male or female. The first flag says the person is definitely male or female, the second that the verse “to the male and to the female” excludes others. If it did, teruma he touched would not be burned either; the Gemara answers that the verse is needed for Rabbi Yitzḥak’s teaching. That Rabbi Yitzḥak is left unnamed because several catalog entries fit. -/
namespace Talmud.TumtumAndTheTempleEntry
open Catalog

def paragraph9 : List String := ["ורב", "מאי", "שנא", "ביאת", "מקדש", "דלא", "דכתיב", "מזכר", "ועד", "נקבה", "תשלחו", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]
def paragraph10 : List String := ["אי", "הכי", "תרומה", "נמי", "לא", "נשרוף", "דכתיב", "(ויקרא", "טו,", "לג)", "והזב", "את", "זובו", "לזכר", "ולנקבה", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]
def paragraph11 : List String := ["ההוא", "מבעי", "ליה", "לכדרבי", "יצחק", "דאמר", "רבי", "יצחק", "לזכר", "לרבות", "את", "המצורע", "למעינותיו", "ולנקבה", "לרבות", "את", "המצורעת", "למעינותיה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev liableEntry (definiteSex impure : Bool) := definiteSex && impure
abbrev burnTeruma (definiteSex verseExcludes : Bool) := definiteSex || !verseExcludes

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["ורב", "מאי", "שנא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 7 = ["זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]) ∧
    (liableEntry d true = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d e : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 6 = ["אי", "הכי", "תרומה", "נמי", "לא", "נשרוף"]) ∧
    (burnTeruma d e = true ↔ d = true ∨ e = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> decide

end Talmud.TumtumAndTheTempleEntry
