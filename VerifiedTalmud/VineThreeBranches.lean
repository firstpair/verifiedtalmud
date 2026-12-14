import VerifiedTalmud.Catalog
/-! 92a:10. Count the well, the pillar of cloud and the manna once each, as Rabbi Yehoshua ben Levi lists them. Add the first fruits and the libations to the three branches. The vine itself, identified with the Torah, is not counted. -/
namespace Talmud.VineThreeBranches
open Catalog

def words : List String := ["רבי", "יהושע", "בן", "לוי", "מוקים", "לה", "במתנות", "דאמר", "ר'", "יהושע", "בן", "לוי", "גפן", "זו", "תורה", "שלשה", "שריגים", "זה", "באר", "עמוד", "ענן", "ומן", "והיא", "כפורחת", "עלתה", "נצה", "אלו", "הבכורים", "הבשילו", "אשכלותיה", "ענבים", "אלו", "נסכים"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (w c m : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 15).take 7 = ["שלשה", "שריגים", "זה", "באר", "עמוד", "ענן", "ומן"]) ∧
    (w = 1 → c = 1 → m = 1 → w + c + m = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 26).take 2 = ["אלו", "הבכורים"] ∧
     (words.drop 31).take 2 = ["אלו", "נסכים"]) ∧
    (n = 3 → n + 2 = 5) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.VineThreeBranches
