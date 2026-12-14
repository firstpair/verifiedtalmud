import VerifiedTalmud.Catalog
/-! 49a:1–2. Let p be the pledged part and u the unsecured part of a debt d in one unit. Under the second view the lender acquires only up to the value p of the pledge. Subtraction is truncated at zero. -/
namespace Talmud.PledgeAgainstHalf
open Catalog

def paragraph1 : List String := ["אלא", "משכון", "דנקיט", "למה", "ליה", "אלא", "לאו", "שמע", "מיניה", "מאי", "אינו", "משמט", "דקאמר", "רבן", "שמעון", "בן", "גמליאל", "אינו", "משמט", "בכולו", "ומאי", "משמט", "דקאמר", "רבי", "יהודה", "הנשיא", "להך", "פלגא", "דלא", "נקיט", "עליה", "משכון"]
def paragraph2 : List String := ["ובהא", "קמיפלגי", "דרבן", "שמעון", "בן", "גמליאל", "סבר", "כנגד", "כולו", "הוא", "קונה", "ורבי", "יהודה", "הנשיא", "סבר", "כנגדו", "הוא", "קונה"]

def words : List String := paragraph1 ++ paragraph2


def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 14).take 3 = ["שמעון", "בן", "גמליאל"]) else
  if p = «rabi» then decide ((words.drop 24).take 2 = ["יהודה", "הנשיא"]) else
  false

theorem textualCase (p u d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 26).take 6 = ["להך", "פלגא", "דלא", "נקיט", "עליה", "משכון"]) ∧
    (p + u = d → p = u → 2*u = d) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 39).take 4 = ["כנגד", "כולו", "הוא", "קונה"] ∧
     (words.drop 47).take 3 = ["כנגדו", "הוא", "קונה"]) ∧
    (p ≤ d → (d - p = 0 ↔ p = d)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PledgeAgainstHalf
