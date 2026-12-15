import VerifiedTalmud.Catalog
/-! 81b:8–9. The number is how many people know of the corpse. Rabbi Yoḥanan reads “to you” as plain to you: the impurity is known once two know it. The numbers are the people who know and the whole population, here five as an example. Reish Lakish reads “a way” as public: it is known only when everyone knows. The baraita’s “one at the end of the world” fits neither, so the Gemara calls the rule a received halakha. -/
namespace Talmud.HowManyMustKnowTheImpurity
open Catalog

def paragraph8 : List String := ["לר'", "יוחנן", "דאמר", "לכם", "במחוורת", "לכם", "עד", "דידעי", "בה", "תרין"]
def paragraph9 : List String := ["לרשב\"ל", "דאמר", "כדרך", "עד", "דידעי", "כולי", "עלמא"]

def words : List String := paragraph8 ++ paragraph9
abbrev knownByYochanan (knowers : Nat) : Bool := decide (2 ≤ knowers)
abbrev knownByLakish (knowers everyone : Nat) : Bool := decide (knowers = everyone)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["לר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 1 = ["לרשב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 6).take 4 = ["עד", "דידעי", "בה", "תרין"]) ∧
    (knownByYochanan 2 = true ∧ knownByYochanan 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 13).take 4 = ["עד", "דידעי", "כולי", "עלמא"]) ∧
    (knownByLakish 5 5 = true ∧ knownByLakish 2 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HowManyMustKnowTheImpurity
