import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 85a:1–3. The flags mark that the person is male and of priestly descent: the verse says the sons of Aaron and not the daughters, so a daughter is not bound. The flags mark derivation from “they shall not take” and from the impurity verse. The answer is that it is learned from “they shall not take”; either source suffices for the exemption. -/
namespace Talmud.WomenAndThePriestlyImpurityVerse
open Catalog

def paragraph1 : List String := ["והרי", "טומאה", "דלאו", "שאין", "שוה", "בכל", "וטעמא", "דכתב", "רחמנא", "בני", "אהרן", "ולא", "בנות", "אהרן", "הא", "לאו", "הכי", "ה\"א", "נשים", "חייבות", "מאי", "טעמא", "לאו", "משום", "דרב", "יהודה", "אמר", "רב"]
def paragraph2 : List String := ["לא", "דגמרינן", "מלא", "יקחו"]
def paragraph3 : List String := ["איכא", "דאמרי", "קיחה", "איצטריכא", "ליה", "ס\"ד", "אמינא", "ליגמר", "מטומאה", "קמשמע", "לן"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev boundByImpurity (male priestly : Bool) : Bool := male && priestly
abbrev womenExempt (fromTaking fromImpurity : Bool) : Bool := fromTaking || fromImpurity

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 24).take 2 = ["דרב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 26).take 2 = ["אמר", "רב"]) else
  false


def participant (p : Person) : Bool :=
  if p = «aaron» then decide ((paragraph1.drop 9).take 2 = ["בני", "אהרן"]) else
  false

theorem textualCase (m p : Bool) :
    (participant «aaron» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["בני", "אהרן", "ולא", "בנות", "אהרן"]) ∧
    (boundByImpurity m p = true ↔ m = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (i : Bool) :
    (participant «aaron» = true) ∧
    ((inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 29).take 3 = ["דגמרינן", "מלא", "יקחו"]) ∧
    (womenExempt true i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WomenAndThePriestlyImpurityVerse
