import VerifiedTalmud.Catalog
/-! 78b:2–3. The flags mark bread inside the Temple courtyard and bread inside the wall of Beit Pagei; the last flag selects Rabbi Yoḥanan rather than Reish Lakish. He reads “with” in the verse as requiring the bread to be near the offering. -/
namespace Talmud.ThanksgivingBreadOutsideTheWall
open Catalog

def paragraph2 : List String := ["גמ׳", "מאי", "חוץ", "לחומה", "רבי", "יוחנן", "אמר", "חוץ", "לחומת", "בית", "פאגי", "וריש", "לקיש", "אמר", "חוץ", "לחומת", "העזרה"]
def paragraph3 : List String := ["ריש", "לקיש", "אמר", "חוץ", "לחומת", "העזרה", "בעינן", "על", "בסמוך"]

def words : List String := paragraph2 ++ paragraph3
abbrev breadSanctified (insideCourtyard insideBeitPagi yochanan : Bool) : Bool := if yochanan then insideBeitPagi else insideCourtyard

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 12).take 1 = ["לקיש"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 4 = ["חוץ", "לחומת", "בית", "פאגי"]) ∧
    (breadSanctified false true true = true ∧ breadSanctified false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 23).take 3 = ["בעינן", "על", "בסמוך"]) ∧
    (breadSanctified c p false = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.ThanksgivingBreadOutsideTheWall
