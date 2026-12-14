import VerifiedTalmud.Catalog
/-! 121a:1–3. The flags mark slaughter in a marble house and convulsing afterwards. The first case has both and the second neither. The flag is the direction of his dissent. The question as posed admits exactly two readings. -/
namespace Talmud.LenientOrStringent
open Catalog

def paragraph1 : List String := ["קירב", "מיתתו", "מאי", "בינייהו"]
def paragraph2 : List String := ["דשחטיה", "בביתא", "דשישא", "ופרכיס", "אי", "נמי", "דשחטיה", "בברא", "ולא", "פרכיס:"]
def paragraph3 : List String := ["רבי", "יהודה", "אומר", "לא", "כל", "וכו':", "איבעיא", "להו", "רבי", "יהודה", "בן", "בבא", "לקולא", "פליג", "או", "לחומרא", "פליג"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev sameSetting (cold convulsed : Bool) := cold == convulsed
abbrev lenient (direction : Bool) := direction

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-bava» then decide ((words.drop 23).take 3 = ["יהודה", "בן", "בבא"]) else
  false

theorem textualCase (c p : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 4).take 4 = ["דשחטיה", "בביתא", "דשישא", "ופרכיס"]) ∧
    (sameSetting c p = true ↔ c = p) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yehudah-b-bava» = true ∧
     (words.drop 26).take 5 = ["לקולא", "פליג", "או", "לחומרא", "פליג"]) ∧
    (lenient a ≠ lenient b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LenientOrStringent
