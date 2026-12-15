import VerifiedTalmud.Catalog
/-! 65b:1. Measure the two categories separately and assume no unrelated disqualification. Apply Yehuda’s non-nullification principle to a mixture with a positive qualifying component. -/
namespace Talmud.MinorityComponentInThePassoverCup
open Catalog

def words : List String := ["דם", "שהנפש", "יוצאה", "בו", "מכפר", "דם", "שאין", "הנפש", "יוצאה", "בו", "אינו", "מכפר", "אלא", "ר'", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם"]

abbrev qualifies (lifeBlood _other : Nat) := 0 < lifeBlood

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 12 = ["דם", "שהנפש", "יוצאה", "בו", "מכפר", "דם", "שאין", "הנפש", "יוצאה", "בו", "אינו", "מכפר"]) ∧
    (¬ qualifies 0 n ∧ qualifies (n+1) 0) := by
  refine ⟨by decide, ?_⟩
  simp [qualifies]

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 9 = ["אלא", "ר'", "יהודה", "לטעמיה", "דאמר", "אין", "דם", "מבטל", "דם"]) ∧
    (0 < a → a < b → qualifies a b ∧ a+a < a+b) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies; omega

end Talmud.MinorityComponentInThePassoverCup
