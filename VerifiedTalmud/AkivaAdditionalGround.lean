import VerifiedTalmud.Catalog
/-! 15a:4. Use the default branch only for the opening view. The word אף adds a second ground while preserving the first. In this case any nonempty list yields impurity. Both lists pass that test even though their sizes differ. Compare only the first two positions in the passage. -/
namespace Talmud.AkivaAdditionalGround
open Catalog

def words : List String := ["וכן", "כששהתה", "מעת", "לעת", "ומפקידה", "לפקידה", "בועלה", "מטמא", "משום", "מגע", "ואינו", "מטמא", "משום", "בועל", "רבי", "עקיבא", "אומר", "אף", "מטמא", "משום", "בועל", "רבי", "יהודה", "בנו", "של", "רבן", "יוחנן", "בן", "זכאי", "אומר", "בעלה", "נכנס", "להיכל", "ומקטיר", "קטורת"]

def grounds (p : Person) : List String := if p = «rabbi-akiva» then ["contact", "intercourse"] else ["contact"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 15).take 1 = ["עקיבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 3 = ["מטמא", "משום", "מגע"] ∧
     (words.drop 14).take 7 = ["רבי", "עקיבא", "אומר", "אף", "מטמא", "משום", "בועל"]) ∧
    ((grounds «rabbi-akiva»).dropLast = ["contact"] ∧ (grounds «rabbi-akiva»).getLast? = some "intercourse") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Person) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 4 = ["ואינו", "מטמא", "משום", "בועל"] ∧
     (words.drop 17).take 4 = ["אף", "מטמא", "משום", "בועל"]) ∧
    (p ≠ «rabbi-akiva» → ((grounds p).isEmpty = (grounds «rabbi-akiva»).isEmpty ∧ (grounds p).length + 1 = (grounds «rabbi-akiva»).length)) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [grounds, h]

end Talmud.AkivaAdditionalGround
