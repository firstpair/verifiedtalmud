import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60b:2–3. The decree followed an incident at a forbidden assembly. The second flag marks an assembly of that kind. He limits it to the Jordan and a boat, as in the incident. The passage argues that Sabbath and festival are still alike. -/
namespace Talmud.NailedSandalAndGatherings
open Catalog

def paragraph2 : List String := ["בשבת", "מ\"ט", "דאיכא", "כינופיא", "בי\"ט", "נמי", "איכא", "כינופיא", "תענית", "צבור", "איכא", "כינופיא", "ליתסר", "מעשה", "כי", "הוה", "בכינופיא", "דאיסורא", "הכא", "כינופיא", "דהתירא", "הוה"]
def paragraph3 : List String := ["ואפילו", "לר'", "חנינא", "בן", "עקיבא", "דאמר", "לא", "אסרו", "אלא", "בירדן", "ובספינה", "וכמעשה", "שהיה", "הני", "מילי", "ירדן", "דשאני", "משאר", "נהרות", "אבל", "י\"ט", "ושבת", "כי", "הדדי", "נינהו", "דתנן", "אין", "בין", "י\"ט", "לשבת", "אלא", "אוכל", "נפש", "בלבד"]

def words : List String := paragraph2 ++ paragraph3
abbrev decreed (gathering forbiddenAssembly : Bool) := gathering && forbiddenAssembly
abbrev haninaLimit (jordan boat : Bool) := jordan && boat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-akiva» then decide ((words.drop 24).take 4 = ["חנינא", "בן", "עקיבא", "דאמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-hanina-b-akiva» = true ∧
     (words.drop 16).take 2 = ["בכינופיא", "דאיסורא"]) ∧
    (decreed true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (j b : Bool) :
    (inPassage «rabbi-hanina-b-akiva» = true ∧
     (words.drop 28).take 5 = ["לא", "אסרו", "אלא", "בירדן", "ובספינה"]) ∧
    (haninaLimit j b = true ↔ j = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases b <;> decide

end Talmud.NailedSandalAndGatherings
