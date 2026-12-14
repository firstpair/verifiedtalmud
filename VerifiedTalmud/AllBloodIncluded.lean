import VerifiedTalmud.Catalog
/-! 22a:18–19. The flags record sacrificial blood, lifeblood and the application of the general phrase. The speaker is named only by abbreviation. The teaching, assigned to Rabbi Yehuda, first derives only sacrificial lifeblood. -/
namespace Talmud.AllBloodIncluded
open Catalog

def paragraph18 : List String := ["אמר", "ר\"נ", "בר", "יצחק", "אף", "אנן", "נמי", "תנינא", "דתניא", "דם", "מה", "ת\"ל", "(ויקרא", "יז,", "י)", "כל", "דם"]
def paragraph19 : List String := ["לפי", "שנאמר", "כי", "הדם", "הוא", "בנפש", "יכפר", "אין", "לי", "אלא", "דם", "קדשים", "שהנפש", "יוצאה", "בו", "שהוא", "מכפר", "דם", "חולין", "ודם", "התמצית", "מנין", "ת\"ל", "כל", "דם", "סתם", "סיפרא", "מני", "ר'", "יהודה", "היא:"]

def words : List String := paragraph18 ++ paragraph19
abbrev included (sacred lifeblood general : Bool) := general || (sacred && lifeblood)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 2 = ["יהודה", "היא:"]) else
  false

theorem textualCase (s l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 4 = ["אף", "אנן", "נמי", "תנינא"]) ∧
    (included s l true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 8 = ["אין", "לי", "אלא", "דם", "קדשים", "שהנפש", "יוצאה", "בו"]) ∧
    (included s l false = true ↔ s = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.AllBloodIncluded
