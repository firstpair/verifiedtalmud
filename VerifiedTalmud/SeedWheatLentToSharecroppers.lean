import VerifiedTalmud.Catalog
/-! 74b:11. The flags mark a loan for seeding and a loan to one’s own sharecroppers; a loan for food is not permitted. He took the lower of the two prices, at lending and at harvest, as a stringency upon himself and not as the law. Rabban Gamliel of the Mishnah is taken as Rabban Gamliel of Yavneh. -/
namespace Talmud.SeedWheatLentToSharecroppers
open Catalog

def words : List String := ["מתני׳", "מלוה", "אדם", "את", "אריסיו", "חטין", "בחטין", "לזרע", "אבל", "לא", "לאכול", "שהיה", "רבן", "גמליאל", "מלוה", "את", "אריסיו", "חטין", "בחטין", "לזרע", "ביוקר", "והוזלו", "או", "בזול", "והוקרו", "נוטל", "מהן", "כשער", "הזול", "ולא", "מפני", "שהלכה", "כן", "אלא", "שרצה", "להחמיר", "על", "עצמו:"]

abbrev mayLendWheatForWheat (forSeed sharecropper : Bool) := forSeed && sharecropper
abbrev repaidRate (whenLent atHarvest : Nat) : Nat := min whenLent atHarvest

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 11).take 3 = ["שהיה", "רבן", "גמליאל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 10 = ["מלוה", "אדם", "את", "אריסיו", "חטין", "בחטין", "לזרע", "אבל", "לא", "לאכול"]) ∧
    (mayLendWheatForWheat true true = true ∧ mayLendWheatForWheat false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 25).take 4 = ["נוטל", "מהן", "כשער", "הזול"]) ∧
    (repaidRate a b ≤ a ∧ repaidRate a b ≤ b ∧ (a ≤ b → repaidRate a b = a)) := by
  refine ⟨by decide, ?_⟩
  unfold repaidRate
  omega

end Talmud.SeedWheatLentToSharecroppers
