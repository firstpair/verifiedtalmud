import VerifiedTalmud.Catalog
/-! 62b:6–9. The first flag marks that the seven agents were applied, the second that the stain remained. It is dye, and the pure items handled are pure. The first flag marks blood certainly from a menstruating woman, the second that Rebbi taught the ruling. Reish Lakish says that if Rebbi did not teach it, Rabbi Ḥiyya could not know it; the model makes the nullification of certain blood depend on that. -/
namespace Talmud.SevenAgentsOnTheStain
open Catalog

def paragraph6 : List String := ["איתיביה", "רבי", "יוחנן", "לריש", "לקיש", "הטבילו", "ועשה", "על", "גביו", "טהרות", "והעביר", "עליו", "ז'", "סמנין", "ולא", "עבר", "הרי", "זה", "צבע", "וטהרותיו", "טהורות", "ואין", "צריך", "להטביל"]
def paragraph7 : List String := ["אמר", "ליה", "הנח", "לכתמים", "דרבנן"]
def paragraph8 : List String := ["והתני", "רבי", "חייא", "דם", "הנדה", "ודאי", "מעביר", "עליו", "ז'", "סמנין", "ומבטלו"]
def paragraph9 : List String := ["אמר", "ליה", "רבי", "לא", "שנה", "רבי", "חייא", "מנא", "ליה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev pureAsDye (sevenAgents stainRemains : Bool) : Bool := sevenAgents && stainRemains
abbrev nullifiedByAgents (certainBlood rebbiTaught : Bool) : Bool := !certainBlood || rebbiTaught

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["איתיביה", "רבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 2 = ["לריש", "לקיש"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 29).take 3 = ["והתני", "רבי", "חייא"]) else
  if p = «rabi» then decide ((words.drop 41).take 3 = ["ליה", "רבי", "לא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 5 = ["ולא", "עבר", "הרי", "זה", "צבע"]) ∧
    (pureAsDye s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 43).take 6 = ["לא", "שנה", "רבי", "חייא", "מנא", "ליה"]) ∧
    (nullifiedByAgents true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SevenAgentsOnTheStain
