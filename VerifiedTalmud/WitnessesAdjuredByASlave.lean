import VerifiedTalmud.Catalog
/-! 35a:15–16. The flags mark that the testimony benefits the one who adjures and that he asked them himself. Neither a demand sent through a slave nor one made by the defendant on the plaintiff’s behalf makes them liable. The verse reads “to him”: liability arises only when the witness fails to testify for the one who adjured him himself; for another he is exempt. Rabbi Elazar, who gives the derivation, is not named because ר״א does not settle which Sage. -/
namespace Talmud.WitnessesAdjuredByASlave
open Catalog

def paragraph15 : List String := ["שלח", "ביד", "עבדו", "וכו':", "ת\"ר", "שלח", "ביד", "עבדו", "או", "שאמר", "להן", "הנתבע", "משביעני", "עליכם", "שאם", "אתם", "יודעין", "לו", "עדות", "שתבואו", "ותעידוהו", "יכול", "יהו", "חייבין", "ת\"ל", "אם", "לא", "יגיד", "ונשא", "עונו"]
def paragraph16 : List String := ["מאי", "תלמודא", "אמר", "ר\"א", "אם", "לוא", "יגיד", "כתיב", "אם", "לו", "לא", "יגיד", "ונשא", "עונו", "ואם", "לאחר", "לא", "יגיד", "פטור:"]

def words : List String := paragraph15 ++ paragraph16
abbrev liable (adjurerIsBeneficiary personallyAsked : Bool) : Bool := adjurerIsBeneficiary && personallyAsked

theorem textualCase  :
    ((words.drop 5).take 7 = ["שלח", "ביד", "עבדו", "או", "שאמר", "להן", "הנתבע"]) ∧
    (liable false true = false ∧ liable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 44).take 4 = ["ואם", "לאחר", "לא", "יגיד"]) ∧
    (liable b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WitnessesAdjuredByASlave
