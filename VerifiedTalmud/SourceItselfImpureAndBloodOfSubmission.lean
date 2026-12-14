import VerifiedTalmud.Catalog
/-! 71a:13–15. Ze’eiri: whether the place of the source is impure. For the first tanna it is, so blood passing it after death still imparts impurity as a stain. The flags mark the first tanna’s view and blood uprooted after death. Rav Yehuda: “blood of submission”, blood of the living and the dead mixed. The flags mark the first tanna’s view and such mixed blood. -/
namespace Talmud.SourceItselfImpureAndBloodOfSubmission
open Catalog

def paragraph13 : List String := ["אמר", "(רבי)", "זעירי", "מקור", "מקומו", "טמא", "איכא", "בינייהו"]
def paragraph14 : List String := ["ומודה", "רבי", "יהודה"]
def paragraph15 : List String := ["מכלל", "דתנא", "קמא", "סבר", "באהל", "נמי", "מטמא", "אמר", "רב", "יהודה", "דם", "תבוסה", "איכא", "בינייהו"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev stainImpure (firstTanna afterDeath : Bool) := firstTanna || !afterDeath
abbrev tentImpure (firstTanna mixed : Bool) := firstTanna || mixed

def inPassage (p : Person) : Bool :=
  if p = «zeiri» then decide ((words.drop 2).take 3 = ["זעירי", "מקור", "מקומו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 3 = ["ומודה", "רבי", "יהודה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 18).take 4 = ["אמר", "רב", "יהודה", "דם"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 5 = ["מקור", "מקומו", "טמא", "איכא", "בינייהו"]) ∧
    (stainImpure f a = false ↔ f = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (f m : Bool) :
    (inPassage «zeiri» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 4 = ["דם", "תבוסה", "איכא", "בינייהו"]) ∧
    (tentImpure f m = false ↔ f = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases m <;> decide

end Talmud.SourceItselfImpureAndBloodOfSubmission
