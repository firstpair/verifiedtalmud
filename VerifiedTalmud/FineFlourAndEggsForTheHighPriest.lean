import VerifiedTalmud.Catalog
/-! 18a:12–14. The flags mark that the offering atones for all Israel and that the priest knows the sinners. He knows his fellow priests and can bring them to repentance; not all Israel. Ravina’s proverb (Ravina taken as Ravina I) follows. The flags mark that the food loosens the bowels and that it arouses. Food that arouses is withheld even if it loosens. -/
namespace Talmud.FineFlourAndEggsForTheHighPriest
open Catalog

def paragraph12 : List String := ["אי", "הכי", "פר", "נמי", "על", "חטא", "הוא", "דאתי", "פר", "כיון", "דעליו", "ועל", "אחיו", "הכהנים", "הוא", "דאתי", "באחיו", "הכהנים", "אי", "איכא", "איניש", "דאית", "ביה", "מילתא", "מידע", "ידע", "ליה", "ומהדר", "ליה", "בתשובה", "בכולהו", "ישראל", "לא", "ידע"]
def paragraph13 : List String := ["אמר", "רבינא", "היינו", "דאמרי", "אינשי", "אי", "בר", "אחתיך", "דיילא", "הוי", "חזי", "בשוקא", "קמיה", "לא", "תחליף"]
def paragraph14 : List String := ["כל", "שבעת", "הימים", "לא", "היו", "מונעין", "וכו'", "תניא", "רבי", "יהודה", "בן", "נקוסא", "אומר", "מאכילין", "אותו", "סלתות", "וביצים", "כדי", "למסמסו", "אמרו", "לו", "כל", "שכן", "שאתה", "מביאו", "לידי", "חימום"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev distraught (forAllIsrael knowsTheSinners : Bool) : Bool := forAllIsrael && !knowsTheSinners
abbrev rabbisPermit (loosens arouses : Bool) : Bool := loosens && !arouses

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 34).take 3 = ["אמר", "רבינא", "היינו"]) else
  if p = «rabbi-yehuda-b-nekosa» then decide ((words.drop 57).take 4 = ["רבי", "יהודה", "בן", "נקוסא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehuda-b-nekosa» = true ∧
     (words.drop 30).take 4 = ["בכולהו", "ישראל", "לא", "ידע"]) ∧
    (distraught true false = true ∧ distraught a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-yehuda-b-nekosa» = true ∧
     (words.drop 70).take 6 = ["כל", "שכן", "שאתה", "מביאו", "לידי", "חימום"]) ∧
    (rabbisPermit true true = false ∧ rabbisPermit true false = true ∧ rabbisPermit false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FineFlourAndEggsForTheHighPriest
