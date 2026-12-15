import VerifiedTalmud.Catalog
/-! 25b:10–12. Rabbi Yoḥanan holds that a reserved fetus stays reserved and reads the dispute as one about when offspring of sacrificial animals become sacred. The first flag says they become sacred in the womb, the second that the mother was pregnant when consecrated. When she conceived after consecration the fetus found at slaughter is sacred exactly on the in-the-womb view. On the alternative answer both baraitot hold that offspring become sacred at birth; the first speaks of a mother pregnant when consecrated, whose unreserved fetus was consecrated with her, so it is sacred whatever view of offspring one takes. -/
namespace Talmud.ReservedFetusAndTheTwoBaraitot
open Catalog

def paragraph10 : List String := ["אמר", "לך", "רבי", "יוחנן", "דכ\"ע", "אם", "שיירו", "משוייר", "והני", "תנאי", "בהא", "קמיפלגי", "דמר", "סבר", "ולדי", "קדשים", "בהוייתן", "הן", "קדושים", "ומר", "סבר", "ולדי", "קדשים", "במעי", "אמן", "הן", "קדושים"]
def paragraph11 : List String := ["ואיבעית", "אימא", "לא", "קשיא", "כאן", "בשהקדישה", "ולבסוף", "נתעברה"]
def paragraph12 : List String := ["כאן", "בשנתעברה", "ולבסוף", "הקדישה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev fetusSacred (sanctifiedInWomb pregnantBeforeConsecration : Bool) : Bool := sanctifiedInWomb || pregnantBeforeConsecration

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["אמר", "לך", "רבי", "יוחנן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["ולדי", "קדשים", "במעי", "אמן", "הן", "קדושים"]) ∧
    (fetusSacred w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 4 = ["כאן", "בשנתעברה", "ולבסוף", "הקדישה"]) ∧
    (fetusSacred w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.ReservedFetusAndTheTwoBaraitot
