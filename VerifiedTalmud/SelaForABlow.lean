import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50b:9–11. The sela of the Torah is four dinars, or eight half-dinars; the sela of the Sages’ fines is what people call a sela, half a dinar. The amount is counted in half-dinars. The story continues beyond the paragraph. -/
namespace Talmud.SelaForABlow
open Catalog

def paragraph9 : List String := ["מאי", "קמשמע", "לן", "תנינא", "חמש", "סלעים", "של", "בן", "וכו'"]
def paragraph10 : List String := ["ושל", "דבריהם", "כסף", "מדינה", "איצטריכא", "ליה", "דתנן", "התוקע", "לחבירו", "נותן", "לו", "סלע", "ולא", "תימא", "סלע", "ארבע", "זוזי", "אלא", "פלגא", "דזוזא", "דקרי", "אינשי", "סלע", "פלגא", "דזוזא"]
def paragraph11 : List String := ["חנן", "בישא", "תקע", "ליה", "לההוא", "גברא", "אתא", "לקמיה", "דרב", "הונא", "אמר", "ליה", "הב", "ליה", "פלגא", "דזוזא", "הות", "איכא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev halfDinarsPerSela (provincial : Bool) : Nat := if provincial then 1 else 8
abbrev fine (blows : Nat) (provincial : Bool) : Nat := blows * halfDinarsPerSela provincial

def inPassage (p : Person) : Bool :=
  if p = «hanan-the-wicked» then decide ((words.drop 34).take 2 = ["חנן", "בישא"]) else
  if p = «rav-huna» then decide ((words.drop 42).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «hanan-the-wicked» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 4 = ["חמש", "סלעים", "של", "בן"] ∧
     (words.drop 21).take 8 = ["ולא", "תימא", "סלע", "ארבע", "זוזי", "אלא", "פלגא", "דזוזא"]) ∧
    (halfDinarsPerSela true = 1 ∧ halfDinarsPerSela false = 8 ∧ 5 * halfDinarsPerSela false = 40) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hanan-the-wicked» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 46).take 4 = ["הב", "ליה", "פלגא", "דזוזא"]) ∧
    (fine 1 true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SelaForABlow
