import VerifiedTalmud.Catalog
/-! 61b:7. A true flag marks a woman who is promiscuous. The second flag marks the husband’s act on the way to the rite of the bitter water. The comparison is limited to these two flags. -/
namespace Talmud.ZonahDefinitions
open Catalog

def words : List String := ["וכרבי", "יהודה", "מי", "סבר", "לה", "והתניא", "זונה", "זונה", "כשמה", "דברי", "רבי", "אליעזר", "רבי", "עקיבא", "אומר", "זונה", "זו", "מופקרת", "רבי", "מתיא", "בן", "חרש", "אומר", "אפי'", "הלך", "בעלה", "להשקותה", "ובא", "עליה", "בדרך", "עשאה", "זונה"]

abbrev akivaDef (promiscuous : Bool) := promiscuous
abbrev mattiaDef (promiscuous onTheWay : Bool) := promiscuous || onTheWay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 1 = ["אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 13).take 1 = ["עקיבא"]) else
  if p = «rabbi-mattia-b-heresh» then decide ((words.drop 19).take 3 = ["מתיא", "בן", "חרש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 15).take 3 = ["זונה", "זו", "מופקרת"]) ∧
    (akivaDef p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-mattia-b-heresh» = true ∧
     (words.drop 27).take 5 = ["ובא", "עליה", "בדרך", "עשאה", "זונה"]) ∧
    (mattiaDef p f ≠ akivaDef p ↔ p = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases f <;> decide

end Talmud.ZonahDefinitions
