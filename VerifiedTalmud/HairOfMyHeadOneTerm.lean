import VerifiedTalmud.Catalog
/-! 8b:1–2. The flag marks separate thirty-day terms. Rabbi treats the vow as one long term, so a year of it ends in a single shaving rather than twelve. Three hundred sixty-five terms of thirty days each, as the vow by the days of the solar year implies on the view that he accepted separate terms, come to 10,950 days, thirty years. -/
namespace Talmud.HairOfMyHeadOneTerm
open Catalog

def paragraph1 : List String := ["דר'", "יהודה", "סבר", "לה", "כרבי", "דתנן", "רבי", "אומר", "אין", "זה", "מגלח", "אחת", "לשלשים", "יום", "ואיזהו", "שמגלח", "אחת", "לשלשים", "יום", "האומר", "[הרי]", "עלי", "נזירות", "כשער", "ראשי", "וכעפר", "הארץ", "וכחול", "הים"]
def paragraph2 : List String := ["ורבי", "יהודה", "מי", "סבר", "לה", "כרבי", "והתנן", "הריני", "נזיר", "כמנין", "ימות", "החמה", "וכו'", "א\"ר", "יהודה", "מעשה", "היה", "וכיון", "שהשלים", "מת"]

def words : List String := paragraph1 ++ paragraph2
abbrev shavings (separateTerms : Bool) (days : Nat) : Nat := if separateTerms then days / 30 else 1
abbrev totalDays (terms : Nat) : Nat := terms * 30

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 6).take 5 = ["רבי", "אומר", "אין", "זה", "מגלח"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 4 = ["ורבי", "יהודה", "מי", "סבר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 8 = ["רבי", "אומר", "אין", "זה", "מגלח", "אחת", "לשלשים", "יום"]) ∧
    (shavings false 360 = 1 ∧ shavings true 360 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 44).take 5 = ["מעשה", "היה", "וכיון", "שהשלים", "מת"]) ∧
    (totalDays 365 = 10950 ∧ totalDays 365 / 365 = 30) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HairOfMyHeadOneTerm
