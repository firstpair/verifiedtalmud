import VerifiedTalmud.Catalog
/-! 10a:1–2. Fifteenth of Shevat. Rabbi Chiyya bar Abba. -/
namespace Talmud.FruitsUntilShevat
open Catalog

def paragraph1 : List String := ["ופירות", "נטיעה", "זו", "אסורין", "עד", "ט\"ו", "בשבט", "אם", "לערלה", "ערלה", "ואם", "לרבעי", "רבעי"]
def paragraph2 : List String := ["מה\"מ", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ומטו", "בה", "משמיה", "דר'", "ינאי", "אמר", "קרא", "(ויקרא", "יט,", "כד)", "ובשנה", "הרביעית", "ובשנה", "החמישית"]

def words : List String := paragraph1 ++ paragraph2
abbrev day4403 : Nat := 15

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 15).take 3 = ["חייא", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 0).take 7 = ["ופירות", "נטיעה", "זו", "אסורין", "עד", "ט\"ו", "בשבט"]) ∧
    (day4403 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 13).take 5 = ["מה\"מ", "א\"ר", "חייא", "בר", "אבא"]) ∧
    (day4403 = 15) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FruitsUntilShevat
