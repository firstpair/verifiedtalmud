import VerifiedTalmud.Catalog
/-! 73a:3–4. The same kind forbids in any amount; a different kind forbids when it imparts flavor. The first flag marks the same kind, the second flavor. Rav Dimi reports Rabbi Yoḥanan: one who pours libation wine from a barrel into a cistern, even all day, each bit is nullified as it falls. The flag marks pouring into a cistern. -/
namespace Talmud.DimiOnPouringLibationWine
open Catalog

def paragraph3 : List String := ["זה", "הכלל", "מין", "במינו", "במשהו", "ושלא", "במינו", "בנותן", "טעם:"]
def paragraph4 : List String := ["גמ׳", "כי", "אתא", "רב", "דימי", "א\"ר", "יוחנן", "המערה", "יין", "נסך", "מחבית", "לבור", "אפילו", "כל", "היום", "כולו", "ראשון", "ראשון", "בטל"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbids (sameKind givesTaste : Bool) : Bool := sameKind || givesTaste
abbrev nullified (p : Person) (pouredStream : Bool) : Bool := decide (p = «rav-dimi») && pouredStream

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 12).take 2 = ["רב", "דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 9 = ["זה", "הכלל", "מין", "במינו", "במשהו", "ושלא", "במינו", "בנותן", "טעם:"]) ∧
    (forbids true t = true ∧ forbids false t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 12 = ["המערה", "יין", "נסך", "מחבית", "לבור", "אפילו", "כל", "היום", "כולו", "ראשון", "ראשון", "בטל"]) ∧
    (nullified «rav-dimi» p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DimiOnPouringLibationWine
