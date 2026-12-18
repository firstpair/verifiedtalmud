import VerifiedTalmud.Catalog
/-! 4:5:9. Read the glossary in order and record links between adjacent terms. The verse in the aligned edition is 2 Chronicles 2:15. For any interpretation identifying adjacent terms, the chain suffices to identify the first term with the last. The proof assumes the two lexical identifications supplied here. -/
namespace Talmud.ThreeWordsForTheRaft
open Catalog

def words : List String := ["הִיא", "אַסָּדָא", "הִיא", "אִסְכַדִּיָּא", "הִיא", "רַפְסוֹדוֹת.", "וּנְבִיאֵם", "לְךָ", "רַפְסוֹדוֹת", "אֶל", "יַם", "יָפוֹ."]

inductive Term1774 where | assada | askadya | raphsodot deriving DecidableEq
open Term1774
abbrev direct1774 (a b : Term1774) := (a = assada ∧ b = askadya) ∨ (a = askadya ∧ b = raphsodot)

theorem textualCase (t : Term1774) :
    ((words.drop 0).take 6 = ["הִיא", "אַסָּדָא", "הִיא", "אִסְכַדִּיָּא", "הִיא", "רַפְסוֹדוֹת."] ∧
     (words.drop 6).take 3 = ["וּנְבִיאֵם", "לְךָ", "רַפְסוֹדוֹת"]) ∧
    ((direct1774 assada t ∧ direct1774 t raphsodot) ↔ t = askadya) := by
  refine ⟨by decide, ?_⟩
  cases t <;> simp [direct1774]

theorem consequence {α : Type} (f : Term1774 → α) (h : f assada = f askadya) (k : f askadya = f raphsodot) :
    ((words.drop 0).take 6 = ["הִיא", "אַסָּדָא", "הִיא", "אִסְכַדִּיָּא", "הִיא", "רַפְסוֹדוֹת."] ∧
     (words.drop 8).take 4 = ["רַפְסוֹדוֹת", "אֶל", "יַם", "יָפוֹ."]) ∧
    (f assada = f raphsodot) := by
  refine ⟨by decide, ?_⟩
  exact h.trans k

end Talmud.ThreeWordsForTheRaft
