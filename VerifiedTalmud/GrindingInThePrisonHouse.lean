import VerifiedTalmud.Catalog
/-! 10a:6–7. The flags mark that the husband strays and that measure-for-measure applies. Then his wife strays against him, as “let my wife grind for another” follows “if my heart was enticed”. The flags mark that a wife was brought and that it was so that she would conceive from him. Rabbi Yoḥanan reads “grinding” as transgression for this purpose; Rav Pappa adds a folk saying. -/
namespace Talmud.GrindingInThePrisonHouse
open Catalog

def paragraph6 : List String := ["(שופטים", "טז,", "כא)", "ויהי", "טוחן", "בבית", "האסורים", "א\"ר", "יוחנן", "אין", "טחינה", "אלא", "לשון", "עבירה", "וכן", "הוא", "אומר", "(איוב", "לא,", "י)", "תטחן", "לאחר", "אשתי", "מלמד", "שכל", "אחד", "ואחד", "הביא", "לו", "את", "אשתו", "לבית", "האסורים", "כדי", "שתתעבר", "הימנו", "אמר", "רב", "פפא", "היינו", "דאמרי", "אינשי", "קמי", "דשתי", "חמרא", "חמרא", "קמי", "רפוקא", "גרידיא", "דובלא"]
def paragraph7 : List String := ["וא\"ר", "יוחנן", "כל", "המזנה", "אשתו", "מזננת", "עליו", "שנאמר", "(איוב", "לא,", "ט)", "אם", "נפתה", "לבי", "על", "אשה", "ועל", "פתח", "רעי", "ארבתי", "וכתיב", "תטחן", "לאחר", "אשתי", "ועליה", "יכרעון", "אחרין", "והיינו", "דאמרי", "אינשי", "איהו", "בי", "קארי", "ואיתתיה", "בי", "בוציני"]

def words : List String := paragraph6 ++ paragraph7
abbrev wifeStrays (husbandStrays measureForMeasure : Bool) : Bool := husbandStrays && measureForMeasure
abbrev broughtForChild (broughtWife toConceive : Bool) : Bool := broughtWife && toConceive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 36).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (h m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 52).take 5 = ["כל", "המזנה", "אשתו", "מזננת", "עליו"]) ∧
    (wifeStrays h m = true ↔ h = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases m <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 9 = ["שכל", "אחד", "ואחד", "הביא", "לו", "את", "אשתו", "לבית", "האסורים"]) ∧
    (broughtForChild b c = true ↔ b = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.GrindingInThePrisonHouse
