import VerifiedTalmud.Catalog
/-! 23b:13. Ḥiyya bar Avin transmits Rabbi Yehoshua ben Korḥa’s exhortation to act promptly. The elder daughter preceded the younger by a single night. Nazir 24a names Obed, Jesse, David and Solomon before Rehoboam. The comparison is specific to these lineages and gives no general rate of reward. -/
namespace Talmud.OneNightAndFourGenerations
open Catalog

def words : List String := ["א\"ר", "חייא", "בר", "אבין", "א\"ר", "יהושע", "בן", "קרחה", "לעולם", "יקדים", "אדם", "לדבר", "מצוה", "שבשכר", "לילה", "אחת", "שקדמתה", "בכירה", "לצעירה"]

abbrev lead741 (earlier later : Nat) := later - earlier

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 1).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 5).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 8).take 11 = ["לעולם", "יקדים", "אדם", "לדבר", "מצוה", "שבשכר", "לילה", "אחת", "שקדמתה", "בכירה", "לצעירה"]) ∧
    (lead741 n (n + 1) = 1) := by
  refine ⟨by decide, ?_⟩
  unfold lead741
  omega

theorem consequence  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 14).take 5 = ["לילה", "אחת", "שקדמתה", "בכירה", "לצעירה"]) ∧
    (lead741 0 ["Obed","Jesse","David","Solomon"].length = 4 ∧ lead741 0 4 > lead741 0 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneNightAndFourGenerations
