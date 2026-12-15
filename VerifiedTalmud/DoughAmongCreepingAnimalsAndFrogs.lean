import VerifiedTalmud.Catalog
/-! 80a:9. The numbers count creeping animals and frogs in the house; the pieces follow the majority, the presumption on which Rabbi Yoḥanan burns teruma. With a majority of frogs the pieces are presumed to be from frogs. -/
namespace Talmud.DoughAmongCreepingAnimalsAndFrogs
open Catalog

def words : List String := ["אלא", "איזו", "חזקה", "לרבי", "יוחנן", "ששורפין", "עליה", "את", "התרומה", "כדתנן", "עיסה", "בתוך", "הבית", "ושרצים", "וצפרדעים", "מטפלין", "שם", "ונמצאו", "חתיכות", "בעיסה", "אם", "רוב", "שרצים", "טמאה", "אם", "רוב", "צפרדעים", "טהורה"]

abbrev doughImpure (creeping frogs : Nat) : Bool := decide (creeping > frogs)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["לרבי", "יוחנן"]) else
  false

theorem textualCase (s f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["אם", "רוב", "שרצים", "טמאה"]) ∧
    (s > f → doughImpure s f = true) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [doughImpure]
  omega

theorem consequence (s f : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 4 = ["אם", "רוב", "צפרדעים", "טהורה"]) ∧
    (f > s → doughImpure s f = false) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [doughImpure]
  omega

end Talmud.DoughAmongCreepingAnimalsAndFrogs
