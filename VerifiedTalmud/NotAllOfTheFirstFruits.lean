import VerifiedTalmud.Catalog
/-! 4:4:8. A separation counts only if part of the produce remains. The verse says from the first, not all of the first. -/
namespace Talmud.NotAllOfTheFirstFruits
open Catalog

def words : List String := ["מַה", "טַעֲמָא", "דְרִבִּי", "יִשְׁמָעֵאל", "רֵאשִׁית", "דְּגָנְךָ", "דַּייוֹ", "לְרֵאשִׁית", "שֶׁיְּהֵא", "כְדָגָן.", "מְנַיִין", "שֶלֹּא", "עָשָׂה", "כְלוּם", "עַד", "שֶׁיְּשַׁיֵיר", "מִקְצָת.", "תַּלְמוּד", "לוֹמַר", "מֵרֵאשִׁית", "וְלֹא", "כָל", "רֵאשִׁית."]

abbrev effective (portion total : Nat) : Bool := decide (portion < total)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 4 = ["מַה", "טַעֲמָא", "דְרִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem textualCase (p t : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 10).take 6 = ["מְנַיִין", "שֶלֹּא", "עָשָׂה", "כְלוּם", "עַד", "שֶׁיְּשַׁיֵיר"]) ∧
    (effective p t = true ↔ p < t) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

theorem consequence (t : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 3 = ["מֵרֵאשִׁית", "וְלֹא", "כָל"]) ∧
    (effective t t = false) := by
  refine ⟨by decide, ?_⟩
  simp [effective]

end Talmud.NotAllOfTheFirstFruits
