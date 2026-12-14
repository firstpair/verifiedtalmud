import VerifiedTalmud.Catalog
/-! 7b:8–9. Both follow Rabbi Yehuda. The first flag marks a boat scraping the sea floor and the second the view of the Rabbis. For Rabbi Yehuda the boat counts as the Land only when it scrapes. Rabbi Yehuda is the Tanna Rabbi Yehuda bar Ilai. A perforated pot resting on pegs is like a boat that does not scrape: the Rabbis count it attached, Rabbi Yehuda does not. -/
namespace Talmud.ShipScrapingTheSeaFloor
open Catalog

def paragraph8 : List String := ["אביי", "אמר", "הא", "והא", "ר'", "יהודה", "היא", "ול\"ק", "כאן", "בזמן", "שאין", "הספינה", "גוששת", "כאן", "בזמן", "שהספינה", "גוששת"]
def paragraph9 : List String := ["א\"ר", "זירא", "עציץ", "נקוב", "המונח", "על", "גבי", "יתדות", "באנו", "למחלוקת", "רבי", "יהודה", "ורבנן"]

def words : List String := paragraph8 ++ paragraph9
abbrev likeTheLand (scraping rabbisView : Bool) := scraping || rabbisView

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אביי", "אמר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 3 = ["ר'", "יהודה", "היא"]) else
  if p = «rav-zera» then decide ((words.drop 18).take 1 = ["זירא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 13).take 4 = ["כאן", "בזמן", "שהספינה", "גוששת"]) ∧
    (likeTheLand s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 19).take 6 = ["עציץ", "נקוב", "המונח", "על", "גבי", "יתדות"]) ∧
    (likeTheLand false r = r ∧ likeTheLand s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.ShipScrapingTheSeaFloor
