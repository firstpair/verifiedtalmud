import VerifiedTalmud.Catalog
/-! 18a:10–12. The flags record the presence of the oath clause, of the curse clause and of a link between them. Rava objects to the wording Rav Amram cites from Rav because the two clauses stand apart. Rav Ashi objects that Rava’s wording has a curse and no oath, and proposes a wording with both clauses joined. -/
namespace Talmud.OathJoinedToCurse
open Catalog

def paragraph10 : List String := ["היכי", "דמי", "שבועה", "שיש", "עמה", "אלה", "אמר", "רב", "עמרם", "אמר", "רב", "משביעני", "עליך", "שלא", "נטמאת", "שאם", "נטמאת", "יבואו", "ביך"]
def paragraph11 : List String := ["אמר", "רבא", "אלה", "לחודה", "קיימא", "ושבועה", "לחודה", "קיימא", "אלא", "אמר", "רבא", "משביעני", "עליך", "שאם", "נטמאת", "יבואו", "ביך"]
def paragraph12 : List String := ["אמר", "רב", "אשי", "אלה", "איכא", "שבועה", "ליכא", "אלא", "אמר", "רב", "אשי", "משביעני", "עליך", "שלא", "נטמאת", "ואם", "נטמאת", "יבואו", "ביך"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev valid (oathClause curseClause joined : Bool) := oathClause && curseClause && joined

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 8).take 1 = ["עמרם"]) else
  if p = «rav» then decide ((words.drop 9).take 3 = ["אמר", "רב", "משביעני"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  if p = «rav-ashi» then decide ((words.drop 38).take 1 = ["אשי"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 6 = ["אלה", "לחודה", "קיימא", "ושבועה", "לחודה", "קיימא"]) ∧
    (valid true true j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (c j : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 39).take 4 = ["אלה", "איכא", "שבועה", "ליכא"]) ∧
    (valid false c j = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases j <;> decide

end Talmud.OathJoinedToCurse
