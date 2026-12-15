import VerifiedTalmud.Catalog
/-! 83a:11–12. The flags mark Rabbi Matya ben Ḥarash’s view and a bite by a mad dog. The Rabbis forbid it; only he permits it. The flags mark pain in the throat and a doubt of danger to life. Any doubt of danger to life overrides Shabbat. -/
namespace Talmud.MadDogLiverAndThroatMedicine
open Catalog

def paragraph11 : List String := ["מתני׳", "מי", "שאחזו", "בולמוס", "מאכילין", "אותו", "אפי'", "דברים", "טמאים", "עד", "שיאורו", "עיניו", "מי", "שנשכו", "כלב", "שוטה", "אין", "מאכילין", "אותו", "מחצר", "כבד", "שלו", "ור'", "מתיא", "בן", "חרש", "מתיר"]
def paragraph12 : List String := ["ועוד", "אמר", "ר'", "מתיא", "בן", "חרש", "החושש", "בגרונו", "מטילין", "לו", "סם", "בתוך", "פיו", "בשבת", "מפני", "שהוא", "ספק", "נפשות", "וכל", "ספק", "נפשות", "דוחה", "את", "השבת"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayFeedLiver (mattiaView bittenByMadDog : Bool) : Bool := mattiaView && bittenByMadDog
abbrev overridesShabbat (throatPain doubtfulDanger : Bool) : Bool := throatPain && doubtfulDanger

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mattia-b-heresh» then decide ((words.drop 23).take 3 = ["מתיא", "בן", "חרש"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 16).take 6 = ["אין", "מאכילין", "אותו", "מחצר", "כבד", "שלו"]) ∧
    (mayFeedLiver m b = true ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (t d : Bool) :
    (inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 41).take 4 = ["מפני", "שהוא", "ספק", "נפשות"]) ∧
    (overridesShabbat t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.MadDogLiverAndThroatMedicine
