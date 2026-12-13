import VerifiedTalmud.Catalog
/-! 42a:10. Rav Yosef’s example distinguishes negligence about fire from security against theft. In the reported case the rival treatments of the initial lapse separate exactly when the lapse precedes an unavoidable loss. For the combination of initial negligence and later accident, the ruling of liability selects the version giving priority to the initial lapse. -/
namespace Talmud.TwoReportsOnTheWillowHut
open Catalog

def words : List String := ["ההוא", "גברא", "דאפקיד", "זוזי", "גבי", "חבריה", "אותבינהו", "בצריפא", "דאורבני", "איגנוב", "אמר", "רב", "יוסף", "אע\"ג", "דלענין", "גנבי", "נטירותא", "היא", "לענין", "נורא", "פשיעותא", "היא", "הוה", "תחלתו", "בפשיעה", "וסופו", "באונס", "חייב", "ואיכא", "דאמרי", "אע\"ג", "דלענין", "נורא", "פשיעותא", "היא", "לענין", "גנבי", "נטירותא", "היא", "ותחלתו", "בפשיעה", "וסופו", "באונס", "פטור", "והילכתא", "תחלתו", "בפשיעה", "וסופו", "באונס", "חייב"]

def answer (initialControls negligent finalUnavoidable : Bool) := negligent && (initialControls || !finalUnavoidable)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 11).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (n u : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 4 = ["לענין", "נורא", "פשיעותא", "היא"] ∧
     (words.drop 22).take 6 = ["הוה", "תחלתו", "בפשיעה", "וסופו", "באונס", "חייב"] ∧
     (words.drop 39).take 5 = ["ותחלתו", "בפשיעה", "וסופו", "באונס", "פטור"]) ∧
    (answer true n u ≠ answer false n u ↔ n = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases u <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 44).take 6 = ["והילכתא", "תחלתו", "בפשיעה", "וסופו", "באונס", "חייב"]) ∧
    (answer b true true = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TwoReportsOnTheWillowHut
