import VerifiedTalmud.Catalog
/-! 6a:14–15. The first flag marks a destination whose people know the signatures of the place where the bill was written, the second the need to ratify the document. Bills brought from Akteisfon to Bei Ardeshir need the declaration because the people of Bei Ardeshir do not know the signatures of Akteisfon. Everyone, including Rabba following Rava, requires ratification; the people of Akteisfon frequent the market of Bei Ardeshir and know its signatures, so a bill going there can be ratified without the declaration. -/
namespace Talmud.DeclarationBetweenAkteisfonAndBeiArdeshir
open Catalog

def paragraph14 : List String := ["רב", "חסדא", "מצריך", "מאקטיספון", "לבי", "ארדשיר", "ומבי", "ארדשיר", "לאקטיספון", "לא", "מצריך", "לימא", "קסבר", "לפי", "שאין", "בקיאין", "לשמה", "והני", "גמירי"]
def paragraph15 : List String := ["ותסברא", "והא", "רבה", "אית", "ליה", "דרבא", "אלא", "דכ\"ע", "בעינן", "לקיימו", "והני", "כיון", "דאזלי", "לשוקא", "להתם", "הנך", "ידעי", "בחתימות", "ידא", "דהני"]

def words : List String := paragraph14 ++ paragraph15
abbrev mustDeclare (destinationKnowsSignatures needsRatification : Bool) : Bool := needsRatification && !destinationKnowsSignatures

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 21).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 24).take 1 = ["דרבא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["רב", "חסדא", "מצריך", "מאקטיספון", "לבי", "ארדשיר"]) ∧
    (mustDeclare false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 5 = ["הנך", "ידעי", "בחתימות", "ידא", "דהני"]) ∧
    (mustDeclare true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.DeclarationBetweenAkteisfonAndBeiArdeshir
