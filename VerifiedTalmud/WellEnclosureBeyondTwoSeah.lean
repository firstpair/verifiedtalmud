import VerifiedTalmud.Catalog
/-! 18a:1–2. The area is counted in beit se’a. Rabbi Yehuda limits it to two beit se’a; the Rabbis apply that limit only to a garden or enclosure, and for a pen allow even ten kor (three hundred beit se’a, taking a kor as thirty se’a). The flag marks a pen, courtyard or similar enclosure; the number is the area in beit se’a. Such an enclosure is permitted even at ten kor, while a garden beyond two beit se’a is not. -/
namespace Talmud.WellEnclosureBeyondTwoSeah
open Catalog

def paragraph1 : List String := ["להרחיק", "כל", "שהוא", "ובלבד", "שירבה", "בפסין", "ר'", "יהודה", "אומר", "עד", "בית", "סאתים"]
def paragraph2 : List String := ["אמרו", "לו", "לא", "אמרו", "בית", "סאתים", "אלא", "לגנה", "ולקרפף", "אבל", "אם", "היה", "דיר", "או", "סהר", "או", "מוקצה", "או", "חצר", "אפילו", "בית", "חמשת", "כורין", "אפילו", "בית", "עשרה", "כורין", "מותר", "ומותר", "להרחיק", "כל", "שהוא", "ובלבד", "שירבה", "בפסין:"]

def words : List String := paragraph1 ++ paragraph2
abbrev limitSeah (yehudaView pen : Bool) : Nat := if yehudaView || !pen then 2 else 300
abbrev permitted (pen : Bool) (area : Nat) : Bool := pen || decide (area ≤ 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 3 = ["עד", "בית", "סאתים"]) ∧
    (limitSeah true true = 2 ∧ limitSeah true false = 2 ∧ limitSeah false false = 2 ∧ limitSeah false true = 300) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 31).take 9 = ["אפילו", "בית", "חמשת", "כורין", "אפילו", "בית", "עשרה", "כורין", "מותר"]) ∧
    (permitted true 300 = true ∧ permitted false 3 = false ∧ permitted false 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WellEnclosureBeyondTwoSeah
