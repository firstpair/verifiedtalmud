import VerifiedTalmud.Catalog
/-! 37a:15. The first flag marks the view of Rabbi Yosei ben HaMeshullam, the second that a puncture draws blood, the third that the ear crumbles. For the first tanna it is dried if a puncture draws no drop of blood; for Rabbi Yosei ben HaMeshullam it is dried if it crumbles. The flag marks damage to the cartilage. A firstborn whose ear lost part of its cartilage may be slaughtered, but not one whose ear skin alone was damaged. -/
namespace Talmud.PiercedEarAndTheDriedEar
open Catalog

def words : List String := ["מתני׳", "על", "אלו", "מומין", "שוחטין", "את", "הבכור", "נפגמה", "אזנו", "מן", "החסחוס", "אבל", "לא", "העור", "נסדקה", "אעפ\"י", "שלא", "חסרה", "ניקבה", "מלא", "כרשינה", "או", "שיבשה", "איזהו", "יבשה", "כל", "שתנקב", "ואינה", "מוציאה", "טיפת", "דם", "ר'", "יוסי", "בן", "המשולם", "אומר", "יבשה", "שתהא", "נפרכת:"]

abbrev dried (yoseBenMeshullam bleeds crumbles : Bool) : Bool := if yoseBenMeshullam then crumbles else !bleeds
abbrev earBlemish (cartilage : Bool) : Bool := cartilage

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-hameshullam» then decide ((words.drop 34).take 1 = ["המשולם"]) else
  false

theorem textualCase (b c : Bool) :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 25).take 6 = ["כל", "שתנקב", "ואינה", "מוציאה", "טיפת", "דם"]) ∧
    (dried false false c = true ∧ dried false true c = false ∧ dried true b c = c) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-hameshullam» = true ∧
     (words.drop 7).take 7 = ["נפגמה", "אזנו", "מן", "החסחוס", "אבל", "לא", "העור"]) ∧
    (earBlemish true = true ∧ earBlemish false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiercedEarAndTheDriedEar
