import VerifiedTalmud.CatalogAdditions
/-! Pesachim 87b:9–12. Separate the four kings of Judah named in
Hosea’s heading from the additional king of Israel. The catalog has two
Jeroboams. Only the son of Joash is named in the heading. -/
namespace Talmud.PropheticHeading
open Catalog

def headingWords : List String := ["עוזיה", "יותם", "אחז", "יחזקיה", "מלכי", "יהודה", "ובימי", "ירבעם", "בן", "יואש", "מלך", "ישראל"]

def judah := [«uzziah»,«yotam»,«ahaz»,«hezekiah»]
def heading (prophet king : Person) := prophet = «hoshea-(the-prophet)» ∧ (king ∈ judah ∨ king = «yerovam-(son-of-jehoash)»)
theorem fifth (k : Person) : judah = [«uzziah»,«yotam»,«ahaz»,«hezekiah»] ∧ (heading «hoshea-(the-prophet)» k ∧ k ∉ judah ↔ k = «yerovam-(son-of-jehoash)») := by
  refine ⟨rfl, ?_⟩
  have : «yerovam-(son-of-jehoash)» ∉ judah := by decide
  unfold heading
  grind
def visionWords : List String := ["אמר", "רבי", "יוחנן", "אוי", "לה", "לרבנות", "שמקברת", "את", "בעליה", "שאין", "לך", "כל", "נביא", "ונביא", "שלא", "קיפח", "ארבעה", "מלכים", "בימיו", "שנאמר", "(ישעיהו", "א,", "א)", "חזון", "ישעיהו", "בן", "אמוץ", "אשר", "חזה", "על", "יהודה", "וירושלים", "וגו'"]
def vision (p : Person) : Bool :=
  if p = «isaiah» then decide ((visionWords.drop 23).take 2 = ["חזון", "ישעיהו"]) else
  if p = «amoz» then decide ((visionWords.drop 25).take 2 = ["בן", "אמוץ"]) else
  false
theorem count : vision «isaiah» = true ∧ vision «amoz» = true ∧ judah = [«uzziah»,«yotam»,«ahaz»,«hezekiah»] ∧ (headingWords.take 4 = ["עוזיה","יותם","אחז","יחזקיה"]) ∧ judah.Nodup ∧ judah.length = 4 ∧ «yerovam-(son-of-jehoash)» ∉ judah := by decide
theorem patronymic : headingWords.take 4 = ["עוזיה","יותם","אחז","יחזקיה"] ∧ judah = [«uzziah»,«yotam»,«ahaz»,«hezekiah»] ∧ heading «hoshea-(the-prophet)» «yerovam-(son-of-jehoash)» ∧
    (headingWords.drop 7).take 3 = ["ירבעם","בן","יואש"] := by
  refine ⟨by decide, rfl, ?_⟩
  constructor
  · simp [heading]
  · decide
def report (toKing about : Person) := toKing = «yerovam-(son-of-jehoash)» ∧ about = «amos»
def citation : List String := ["ומנלן", "דלא", "קיבל", "לשון", "הרע", "דכתיב", "(עמוס", "ז,", "י)", "וישלח", "אמציה", "כהן", "בית", "אל", "אל", "ירבעם", "מלך", "ישראל", "לאמר", "קשר", "עליך", "וגו'", "וכתיב", "כי", "כה", "אמר", "עמוס", "בחרב", "ימות", "ירבעם", "וגו'", "אמר", "חס", "ושלום", "אמר", "אותו", "צדיק", "כך", "ואם", "אמר", "מה", "אעשה", "לו", "שכינה", "אמרה", "לו"]
def explanationWords : List String := ["אמר", "ר'", "יוחנן", "מפני", "מה", "זכה", "ירבעם", "בן", "יואש", "מלך", "ישראל", "להמנות", "עם", "מלכי", "יהודה", "מפני", "שלא", "קבל", "לשון", "הרע", "על", "עמוס"]
def explanation (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((explanationWords.drop 1).take 2 = ["ר'", "יוחנן"]) else
  false
def sender (p : Person) : Prop := p = «amaziah-priest-of-bethel» ∧ (citation.drop 10).take 4 = ["אמציה","כהן","בית","אל"]
theorem link (k : Person) :
    report «yerovam-(son-of-jehoash)» «amos» ∧
    sender «amaziah-priest-of-bethel» ∧
    explanation «rabbi-yochanan-b-napacha» = true ∧
    (report k «amos» ↔ heading «hoshea-(the-prophet)» k ∧ k ∉ judah) := by
  refine ⟨by unfold report; decide, by unfold sender; decide, by decide, ?_⟩
  rw [(fifth k).2]
  simp [report]

end Talmud.PropheticHeading
