import VerifiedTalmud.Catalog
/-! 152b:3. Model each until as an exclusive endpoint. Assume sealing precedes decomposition and compare only the two readings of awareness. Job supplies the argument from flesh and Ecclesiastes the return to earth. Before the earlier endpoint both accounts still attribute awareness. -/
namespace Talmud.TheSealAndTheLaterEndpoint
open Catalog

def words : List String := ["מאן", "דאמר", "עד", "שיתעכל", "הבשר", "דכתיב", "(איוב", "יד,", "כב)", "אך", "בשרו", "עליו", "יכאב", "ונפשו", "עליו", "תאבל", "מאן", "דאמר", "עד", "שיסתם", "הגולל", "דכתיב", "(קהלת", "יב,", "ז)", "וישוב", "העפר", "על", "הארץ", "כשהיה", "וגו'"]

abbrev aware267 (limit time : Nat) := time < limit

theorem textualCase (closing decay t : Nat) :
    ((words.drop 2).take 3 = ["עד", "שיתעכל", "הבשר"] ∧
     (words.drop 18).take 3 = ["עד", "שיסתם", "הגולל"]) ∧
    (closing ≤ decay → ((aware267 decay t ∧ ¬ aware267 closing t) ↔ closing ≤ t ∧ t < decay)) := by
  refine ⟨by decide, ?_⟩
  unfold aware267
  omega

theorem consequence (decay closing t : Nat) :
    ((words.drop 9).take 7 = ["אך", "בשרו", "עליו", "יכאב", "ונפשו", "עליו", "תאבל"] ∧
     (words.drop 25).take 5 = ["וישוב", "העפר", "על", "הארץ", "כשהיה"]) ∧
    ((aware267 decay t ∧ aware267 closing t) ↔ t < min decay closing) := by
  refine ⟨by decide, ?_⟩
  unfold aware267
  omega

end Talmud.TheSealAndTheLaterEndpoint
