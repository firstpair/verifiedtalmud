import VerifiedTalmud.Catalog
/-! Pesachim 87b:9–12. Separate the four kings of Judah named in
Hosea’s heading from the additional king of Israel. The catalog has two
Jeroboams. Only the son of Joash is named in the heading. -/
namespace Talmud.PropheticHeading
open Catalog

def headingWords : List String := ["עוזיה", "יותם", "אחז", "יחזקיה", "מלכי", "יהודה", "ובימי", "ירבעם", "בן", "יואש", "מלך", "ישראל"]

def judah := [«uzziah»,«yotam»,«ahaz»,«hezekiah»]
def heading (prophet king : Person) := prophet = «hoshea-(the-prophet)» ∧ (king ∈ judah ∨ king = «yerovam-(son-of-jehoash)»)
theorem fifth (k : Person) : heading «hoshea-(the-prophet)» k ∧ k ∉ judah ↔ k = «yerovam-(son-of-jehoash)» := by
  have : «yerovam-(son-of-jehoash)» ∉ judah := by decide
  unfold heading
  grind
theorem count : judah.Nodup ∧ judah.length = 4 ∧ «yerovam-(son-of-jehoash)» ∉ judah := by decide
theorem patronymic : heading «hoshea-(the-prophet)» «yerovam-(son-of-jehoash)» ∧
    (headingWords.drop 7).take 3 = ["ירבעם","בן","יואש"] := by
  constructor
  · simp [heading]
  · decide
def report (toKing about : Person) := toKing = «yerovam-(son-of-jehoash)» ∧ about = «amos»
theorem link (k : Person) :
    report k «amos» ↔ heading «hoshea-(the-prophet)» k ∧ k ∉ judah := by simp [fifth,report]

end Talmud.PropheticHeading
