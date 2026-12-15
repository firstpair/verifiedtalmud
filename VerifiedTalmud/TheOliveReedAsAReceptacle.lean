import VerifiedTalmud.Catalog
/-! 123b:4. The initial question assumes no cavity. Vary intended use while testing this particular criterion. Nehemya describes looking inside. The aligned explanation identifies the oil-collecting cavity as a functional receptacle. -/
namespace Talmud.TheOliveReedAsAReceptacle
open Catalog

def words : List String := ["גמ׳", "אמאי", "פשוטי", "כלי", "עץ", "הוא", "ופשוטי", "כלי", "עץ", "אינן", "מקבלין", "טומאה", "מ\"ט", "דומיא", "דשק", "בעינן", "תנא", "משמיה", "דר'", "נחמיה", "בשעה", "שמהפך", "בזיתים", "הופכו", "ורואה", "בו:"]

abbrev sackTest (cavity usedAsContainer : Bool) := cavity && usedAsContainer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 19).take 1 = ["נחמיה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 6).take 6 = ["ופשוטי", "כלי", "עץ", "אינן", "מקבלין", "טומאה"] ∧
     (words.drop 13).take 3 = ["דומיא", "דשק", "בעינן"]) ∧
    (sackTest false u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 20).take 6 = ["בשעה", "שמהפך", "בזיתים", "הופכו", "ורואה", "בו:"]) ∧
    (sackTest c true ≠ sackTest false true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheOliveReedAsAReceptacle
