import VerifiedTalmud.Catalog
/-! 22a:3. Count the exact form panav in the scriptural line and Rabbi Yehoshua ben Levi’s comparison. The first use belongs to the verse and the second to the image of carrying a burden. -/
namespace Talmud.LeviFaceEcho
open Catalog

def words : List String := ["(דברים", "ז,", "י)", "ומשלם", "לשונאיו", "אל", "פניו", "להאבידו", "א\"ר", "יהושע", "בן", "לוי", "אילמלא", "מקרא", "כתוב", "אי", "אפשר", "לאומרו", "כביכול", "כאדם", "שנושא", "משוי", "על", "פניו", "ומבקש", "להשליכו", "ממנו"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 6).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 9).take 1 = ["יהושע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 3).take 5 = ["ומשלם", "לשונאיו", "אל", "פניו", "להאבידו"] ∧
     (words.drop 19).take 5 = ["כאדם", "שנושא", "משוי", "על", "פניו"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 8).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) ∧
    (hits.headD 0 < 9 ∧ 11 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviFaceEcho
