import VerifiedTalmud.Catalog
/-! 47a:8–9. The first tanna denies the father the produce of his daughter’s property, while the Sages enacted it for the husband so that he will redeem her. The flags mark the husband and the view of Rabbi Yosei son of Rabbi Yehuda. Without that right the father too might refrain from redeeming her, thinking she holds a purse and can redeem herself; on his view both father and husband eat. -/
namespace Talmud.FatherAndHusbandEatingProduce
open Catalog

def paragraph8 : List String := ["ואינו", "אוכל", "פירות", "בחייה:", "ת\"ר", "האב", "אינו", "אוכל", "פירות", "בחיי", "בתו", "רבי", "יוסי", "ברבי", "יהודה", "אומר", "האב", "אוכל", "פירות", "בחיי", "בתו", "במאי", "קמיפלגי", "ת\"ק", "סבר", "בשלמא", "בעל", "תקינו", "ליה", "רבנן", "פירי", "דא\"כ", "מימנע", "ולא", "פריק"]
def paragraph9 : List String := ["אלא", "אב", "מאי", "איכא", "למימר", "דמימנע", "ולא", "פריק", "בלאו", "הכי", "פריק", "לה", "ור'", "יוסי", "בר'", "יהודה", "סבר", "אב", "נמי", "מימנע", "ולא", "פריק", "סבר", "כיסא", "נקיטא", "עילוה", "תיזיל", "ותפרוק", "נפשה:"]

def words : List String := paragraph8 ++ paragraph9
abbrev eatsProduce (isHusband yoseView : Bool) : Bool := isHusband || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 11).take 4 = ["רבי", "יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 5).take 6 = ["האב", "אינו", "אוכל", "פירות", "בחיי", "בתו"]) ∧
    (eatsProduce false false = false ∧ eatsProduce true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (h y : Bool) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 57).take 5 = ["סבר", "כיסא", "נקיטא", "עילוה", "תיזיל"]) ∧
    (eatsProduce h true = true ∧ (eatsProduce h y = false ↔ h = false ∧ y = false)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases y <;> decide

end Talmud.FatherAndHusbandEatingProduce
