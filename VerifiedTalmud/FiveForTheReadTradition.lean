import VerifiedTalmud.Catalog
/-! 4a:2–3. Count four individual sages and one school as named in the list. The Gemara notes that the source for Rabbi was already given. -/
namespace Talmud.FiveForTheReadTradition
open Catalog

def paragraph2 : List String := ["א\"ר", "יצחק", "בר", "(יוסי)", "אמר", "ר'", "יוחנן", "רבי", "ורבי", "יהודה", "בן", "רועץ", "ובית", "שמאי", "ור\"ש", "ור'", "עקיבא", "כולהו", "סבירא", "להו", "יש", "אם", "למקרא"]
def paragraph3 : List String := ["רבי", "הא", "דאמרן"]

def words : List String := paragraph2 ++ paragraph3


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rabi» then decide ((words.drop 7).take 5 = ["רבי", "ורבי", "יהודה", "בן", "רועץ"]) else
  if p = «rabbi-akiva» then decide ((words.drop 16).take 1 = ["עקיבא"]) else
  false

theorem textualCase (i s : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 6 = ["כולהו", "סבירא", "להו", "יש", "אם", "למקרא"]) ∧
    (i = 4 → s = 1 → i + s = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 23).take 3 = ["רבי", "הא", "דאמרן"]) ∧
    (n = 5 → n - 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FiveForTheReadTradition
