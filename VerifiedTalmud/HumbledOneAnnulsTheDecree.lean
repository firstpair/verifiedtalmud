import VerifiedTalmud.Catalog
/-! 16b:25. The first flag marks that he humbled himself, the second that God issued a decree. Rav reads “Tahkemoni” as “be like Me”: because he humbled himself, he may annul what God decrees. The English identifies the Tahkemonite as David, but the Hebrew of this paragraph does not name him, so he is not listed. The first flag marks that God decreed, the second that the decree was annulled. A decree stands only while it is not annulled, and the humbled one can annul it. -/
namespace Talmud.HumbledOneAnnulsTheDecree
open Catalog

def words : List String := ["תחכמוני", "אמר", "רב", "אמר", "לו", "הקב\"ה", "הואיל", "והשפלת", "עצמך", "תהא", "כמוני", "שאני", "גוזר", "גזרה", "ואתה", "מבטלה"]

abbrev canAnnul (humbled godDecrees : Bool) := humbled && godDecrees
abbrev decreeStands (decreed annulled : Bool) := decreed && !annulled

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 5 = ["הואיל", "והשפלת", "עצמך", "תהא", "כמוני"]) ∧
    (canAnnul true true = true ∧ canAnnul false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 11).take 5 = ["שאני", "גוזר", "גזרה", "ואתה", "מבטלה"]) ∧
    (decreeStands true (canAnnul true true) = false ∧ decreeStands true false = true ∧ decreeStands false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HumbledOneAnnulsTheDecree
