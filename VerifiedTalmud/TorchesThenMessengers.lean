import VerifiedTalmud.Catalog
/-! 22b:11. Torches. Messengers. -/
namespace Talmud.TorchesThenMessengers
open Catalog

def words : List String := ["מתני׳", "בראשונה", "היו", "משיאין", "משואות", "משקלקלו", "הכותים", "התקינו", "שיהו", "שלוחין", "יוצאין"]

abbrev method3448 (samaritansCorrupted : Bool) : String := if samaritansCorrupted then "messengers" else "torches"

theorem textualCase  :
    ((words.drop 0).take 5 = ["מתני׳", "בראשונה", "היו", "משיאין", "משואות"]) ∧
    (method3448 false = "torches") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 6 = ["משקלקלו", "הכותים", "התקינו", "שיהו", "שלוחין", "יוצאין"]) ∧
    (method3448 true = "messengers") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TorchesThenMessengers
