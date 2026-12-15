import VerifiedTalmud.Catalog
/-! 18b:22. The pair gives the dependent offering first and its model second. Rabbi Yoḥanan’s reading makes the provisional guilt offering depend on the sin offering. Of these two readings his would predict the reverse dependence. The text leaves the difficulty standing. -/
namespace Talmud.YohananAndLakishOnWhichOfferingDepends
open Catalog

def words : List String := ["בשלמא", "לרבי", "יוחנן", "היינו", "דקא", "תלי", "לאשם", "בחטאת", "אלא", "לריש", "לקיש", "חטאת", "באשם", "מיבעיא", "ליה", "קשיא"]

abbrev depends (authority : Person) : String × String := if authority = «rabbi-yochanan-b-napacha» then ("guilt","sin") else ("sin","guilt")

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["לרבי", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 9).take 2 = ["לריש", "לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 8 = ["בשלמא", "לרבי", "יוחנן", "היינו", "דקא", "תלי", "לאשם", "בחטאת"]) ∧
    (depends «rabbi-yochanan-b-napacha» = ("guilt","sin")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 8 = ["אלא", "לריש", "לקיש", "חטאת", "באשם", "מיבעיא", "ליה", "קשיא"]) ∧
    (depends «rabbi-shimon-b-lakish» = (depends «rabbi-yochanan-b-napacha»).swap ∧ depends «rabbi-shimon-b-lakish» ≠ depends «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndLakishOnWhichOfferingDepends
