import VerifiedTalmud.Catalog
/-! 13b:3. After removing punctuation, both clauses end in the same four words about seventy years of learning. The second occurrence ends the paragraph. This verifies wording, not a physiological effect. The words immediately before the repeated object are different verbs. The first refers to forgetting and the second to restoring. -/
namespace Talmud.YohananAndTheTwoSeventyYearClauses
open Catalog

def words : List String := ["הרגיל", "בשמן", "זית", "מסייע", "ליה", "לרבי", "יוחנן", "דאמר", "רבי", "יוחנן", "כשם", "שהזית", "משכח", "לימוד", "של", "שבעים", "שנה", "כך", "שמן", "זית", "משיב", "לימוד", "של", "שבעים", "שנה:"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 13).take 4).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 7 = ["כשם", "שהזית", "משכח", "לימוד", "של", "שבעים", "שנה"] ∧
     (words.drop 18).take 7 = ["שמן", "זית", "משיב", "לימוד", "של", "שבעים", "שנה:"]) ∧
    (hits.length = 2 ∧ hits.getLast?.getD 0 + 4 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 10).take 3 = ["כשם", "שהזית", "משכח"] ∧
     (words.drop 17).take 4 = ["כך", "שמן", "זית", "משיב"]) ∧
    (hits.headD 0 = 12 + 1 ∧ hits.getLast? = some (20 + 1) ∧ words[12]? ≠ words[20]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheTwoSeventyYearClauses
