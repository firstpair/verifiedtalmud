import VerifiedTalmud.Catalog
/-! 16b:18–19. The flag says the words were said after the Amida; Rabbi Elazar said them then. The flag says the words were said after the Amida; Rabbi Yoḥanan said them then. -/
namespace Talmud.PrayersOfRabbiElazarAndRabbiYochanan
open Catalog

def paragraph18 : List String := ["ר'", "אלעזר", "בתר", "דמסיים", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתשכן", "בפורינו", "אהבה", "ואחוה", "ושלום", "וריעות", "ותרבה", "גבולנו", "בתלמידים", "ותצליח", "סופנו", "אחרית", "ותקוה", "ותשים", "חלקנו", "בגן", "עדן", "ותקננו", "בחבר", "טוב", "ויצר", "טוב", "בעולמך", "ונשכים", "ונמצא", "יחול", "לבבנו", "ליראה", "את", "שמך", "ותבא", "לפניך", "קורת", "נפשנו", "לטובה."]
def paragraph19 : List String := ["רבי", "יוחנן", "בתר", "דמסיים", "צלותיה", "אמר", "הכי", "יהי", "רצון", "מלפניך", "ה'", "אלהינו", "שתציץ", "בבשתנו", "ותביט", "ברעתנו", "ותתלבש", "ברחמיך", "ותתכסה", "בעזך", "ותתעטף", "בחסידותך", "ותתאזר", "בחנינותך", "ותבא", "לפניך", "מדת", "טובך", "וענותנותך."]

def words : List String := paragraph18 ++ paragraph19
abbrev askedForStudents (p : Person) (afterPrayer : Bool) : Bool := decide (p = «rabbi-elazar-b-pedat») && afterPrayer
abbrev askedToSeeShame (p : Person) (afterPrayer : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && afterPrayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 3 = ["ותרבה", "גבולנו", "בתלמידים"]) ∧
    (askedForStudents «rabbi-elazar-b-pedat» b = b ∧ askedForStudents «rabbi-yochanan-b-napacha» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 59).take 4 = ["שתציץ", "בבשתנו", "ותביט", "ברעתנו"]) ∧
    (askedToSeeShame «rabbi-yochanan-b-napacha» b = b ∧ askedToSeeShame «rabbi-elazar-b-pedat» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PrayersOfRabbiElazarAndRabbiYochanan
