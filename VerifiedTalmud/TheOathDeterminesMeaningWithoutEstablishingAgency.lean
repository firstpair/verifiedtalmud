import VerifiedTalmud.Catalog
/-! 19b:1. Continue Rav Huna son of Rav Yehoshua’s argument from 19a. Use as a necessary condition that an agent acting for a principal cannot exceed the principal’s authority. Numerical labels represent interpretations. The court determines the oath’s meaning even when its members cannot perform the priestly service. -/
namespace Talmud.TheOathDeterminesMeaningWithoutEstablishingAgency
open Catalog

def words : List String := ["מי", "איכא", "מידי", "דאנן", "לא", "מצינן", "למעבד", "ושלוחי", "דידן", "מצו", "עבדי", "הכי", "קאמרי", "ליה", "משביעין", "אנו", "עליך", "על", "דעתינו", "ועל", "דעת", "בית", "דין"]

abbrev agency1609 (principal agent : Prop) := agent → principal
abbrev oath1609 (court speaker : Nat) := speaker = court
def inPassage (p : Person) : Bool := [«rav-huna-b-r-yehoshua»].contains p

theorem textualCase (p a : Prop) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 11 = ["מי", "איכא", "מידי", "דאנן", "לא", "מצינן", "למעבד", "ושלוחי", "דידן", "מצו", "עבדי"]) ∧
    (¬ p → a → ¬ agency1609 p a) := by
  refine ⟨by decide, ?_⟩
  intro hp ha h
  exact hp (h ha)

theorem consequence (n : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 14).take 9 = ["משביעין", "אנו", "עליך", "על", "דעתינו", "ועל", "דעת", "בית", "דין"]) ∧
    (oath1609 n n ∧ ¬ agency1609 False True) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl, fun h => h trivial⟩

end Talmud.TheOathDeterminesMeaningWithoutEstablishingAgency
