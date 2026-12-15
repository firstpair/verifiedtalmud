import VerifiedTalmud.Catalog
/-! 58a:6. Job here identifies the cited book. Compare the references as printed. Check the shared word for people in the two excerpts separately. The first praises help received. -/
namespace Talmud.TwoGuestsAndTwoVersesInJob
open Catalog

def words : List String := ["על", "אורח", "טוב", "מהו", "אומר", "(איוב", "לו,", "כד)", "זכור", "כי", "תשגיא", "פעלו", "אשר", "שוררו", "אנשים", "על", "אורח", "רע", "כתיב", "(איוב", "לז,", "כד)", "לכן", "יראוהו", "אנשים", "וגו'"]

abbrev firstExcerpt := (words.drop 8).take 7
abbrev secondExcerpt := words.drop 22
abbrev firstRef := (words.drop 5).take 3
abbrev secondRef := (words.drop 19).take 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["על", "אורח", "טוב", "מהו", "אומר"] ∧
     (words.drop 15).take 4 = ["על", "אורח", "רע", "כתיב"]) ∧
    (firstRef = ["(איוב","לו,","כד)"] ∧ secondRef = ["(איוב","לז,","כד)"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 7 = ["זכור", "כי", "תשגיא", "פעלו", "אשר", "שוררו", "אנשים"] ∧
     (words.drop 22).take 4 = ["לכן", "יראוהו", "אנשים", "וגו'"]) ∧
    ("אנשים" ∈ firstExcerpt ∧ "אנשים" ∈ secondExcerpt) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGuestsAndTwoVersesInJob
