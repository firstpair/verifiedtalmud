import VerifiedTalmud.Catalog
/-! 19b:10. The first flag marks Rabbi Shimon’s view and the second an animal unfit for the offering it was designated for. Rabbi Shimon lets it be sold without a blemish, since being unfit is itself a blemish. The first flag marks monetary sanctity leaving the animal and the second accepting the argument “since”. He asks whether, since its monetary sanctity leaves, its bodily sanctity should leave too. -/
namespace Talmud.FemaleGuiltOfferingSoldUnblemished
open Catalog

def words : List String := ["ר\"ש", "אומר", "תימכר", "שלא", "במום", "א\"ל", "רב", "חייא", "בר", "אבין", "לר'", "יוחנן", "מיגו", "דנחתא", "ליה", "קדושת", "דמים", "תיחות", "ליה", "נמי", "קדושת", "הגוף"]

abbrev sellWithoutBlemish (shimonView unfitForPurpose : Bool) := shimonView && unfitForPurpose
abbrev bodySanctityLeaves (monetaryLeaves miggoAccepted : Bool) := monetaryLeaves && miggoAccepted

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 6).take 4 = ["רב", "חייא", "בר", "אבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["לר'", "יוחנן"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["תימכר", "שלא", "במום"]) ∧
    (sellWithoutBlemish true u = u ∧ sellWithoutBlemish false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 10 = ["מיגו", "דנחתא", "ליה", "קדושת", "דמים", "תיחות", "ליה", "נמי", "קדושת", "הגוף"]) ∧
    (bodySanctityLeaves true m = m ∧ bodySanctityLeaves false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FemaleGuiltOfferingSoldUnblemished
