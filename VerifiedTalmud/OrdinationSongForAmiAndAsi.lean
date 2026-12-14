import VerifiedTalmud.Catalog
/-! 17a:3–4. The first flag marks people of their kind and the second those who corrupt the law. Ordain such as these, never the corrupt. Rabbi Asi is the Amora of the Land of Israel, the catalog’s rabbi-assi. They call him master of his people, leader of his nation and lamp of light: three titles. -/
namespace Talmud.OrdinationSongForAmiAndAsi
open Catalog

def paragraph3 : List String := ["כי", "סמכו", "רבנן", "לרבי", "אמי", "ולרבי", "אסי", "שרו", "להו", "הכי", "כל", "מן", "דין", "וכל", "מן", "דין", "סמוכו", "לנא", "לא", "תסמכו", "לנא", "לא", "מן", "סרמיסין", "ולא", "מן", "סרמיטין", "ואמרי", "לה", "לא", "מן", "חמיסין", "ולא", "מן", "טורמיסין"]
def paragraph4 : List String := ["ר'", "אבהו", "כי", "הוה", "אתי", "ממתיבתא", "לבי", "קיסר", "נפקן", "אמהתא", "דבי", "קיסר", "לאפיה", "ומשרין", "ליה", "הכי", "רבא", "דעמיה", "ומדברנא", "דאומתיה", "בוצינא", "דנהורא", "בריך", "מתייך", "לשלם"]

def words : List String := paragraph3 ++ paragraph4
abbrev ordain (fromTheseKinds corrupt : Bool) := fromTheseKinds && !corrupt
abbrev titles (master leader lamp : Nat) : Nat := master + leader + lamp

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 3).take 2 = ["לרבי", "אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 5).take 2 = ["ולרבי", "אסי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 35).take 2 = ["ר'", "אבהו"]) else
  false

theorem textualCase (f c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 18).take 9 = ["לא", "תסמכו", "לנא", "לא", "מן", "סרמיסין", "ולא", "מן", "סרמיטין"]) ∧
    (ordain f c = true ↔ f = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases c <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 51).take 6 = ["רבא", "דעמיה", "ומדברנא", "דאומתיה", "בוצינא", "דנהורא"]) ∧
    (titles 1 1 1 = 3 ∧ titles a b c = titles c b a) := by
  refine ⟨by decide, ?_⟩
  unfold titles
  omega

end Talmud.OrdinationSongForAmiAndAsi
