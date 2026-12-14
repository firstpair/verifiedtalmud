import VerifiedTalmud.Catalog
/-! 34b:1–2. Two singular spellings and one plural spelling that counts as two. Tat means two in one language and pat means two in another. -/
namespace Talmud.FourCompartmentsOfTheHeadTefillin
open Catalog

def paragraph1 : List String := ["ת\"ר", "לטטפת", "לטטפת", "לטוטפת", "הרי", "כאן", "ד'", "דברי", "רבי", "ישמעאל"]
def paragraph2 : List String := ["ר\"ע", "אומר", "אינו", "צריך", "טט", "בכתפי", "שתים", "פת", "באפריקי", "שתים"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 8).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((words.drop 10).take 2 = ["ר\"ע", "אומר"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 5 = ["לטטפת", "לטטפת", "לטוטפת", "הרי", "כאן"]) ∧
    (a = 1 → b = 1 → c = 2 → a + b + c = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (tat pat : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 6 = ["טט", "בכתפי", "שתים", "פת", "באפריקי", "שתים"]) ∧
    (tat = 2 → pat = 2 → tat + pat = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourCompartmentsOfTheHeadTefillin
