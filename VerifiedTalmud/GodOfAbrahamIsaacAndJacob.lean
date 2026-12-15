import VerifiedTalmud.Catalog
/-! 117b:11–12. The three clauses of Genesis 12:2 are matched to “God of Abraham”, “God of Isaac” and “God of Jacob” in the first blessing of the Amida, in that order. “And you shall be a blessing”: the blessing concludes with Abraham alone, not with all three. -/
namespace Talmud.GodOfAbrahamIsaacAndJacob
open Catalog

def paragraph11 : List String := ["א\"ר", "שמעון", "בן", "לקיש", "(בראשית", "יב,", "ב)", "ואעשך", "לגוי", "גדול", "זהו", "שאומרים", "אלהי", "אברהם", "ואברכך", "זהו", "שאומרים", "אלהי", "יצחק", "ואגדלה", "שמך", "זהו", "שאומרים", "אלהי", "יעקב"]
def paragraph12 : List String := ["יכול", "יהו", "חותמין", "בכולן", "ת\"ל", "והיה", "ברכה", "בך", "חותמין", "ואין", "חותמין", "בכולן"]

def words : List String := paragraph11 ++ paragraph12
abbrev patriarchs : List Person := [«abraham», «isaac», «jacob»]
abbrev sealsWith (p : Person) : Bool := decide (p = «abraham»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «abraham» then decide ((words.drop 13).take 1 = ["אברהם"]) else
  if p = «isaac» then decide ((words.drop 18).take 1 = ["יצחק"]) else
  if p = «jacob» then decide ((words.drop 24).take 1 = ["יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 7).take 7 = ["ואעשך", "לגוי", "גדול", "זהו", "שאומרים", "אלהי", "אברהם"]) ∧
    (patriarchs.length = 3 ∧ patriarchs.head? = some «abraham» ∧ patriarchs.getLast? = some «jacob») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «abraham» = true ∧
     inPassage «isaac» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 32).take 5 = ["בך", "חותמין", "ואין", "חותמין", "בכולן"]) ∧
    (sealsWith «abraham» = true ∧ ∀ p : Person, sealsWith p = true → p = «abraham») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, fun p h => of_decide_eq_true h⟩

end Talmud.GodOfAbrahamIsaacAndJacob
