import VerifiedTalmud.Catalog
/-! 100a:7–10. Use the indexed Hiyya bar Avin as transmitter of Shmuel’s answer. Both the marsh and the alley belong to neither claimant. Model the contrast with relying on prior ownership, assuming unresolved doubt and no independent evidence. True denotes division without an oath. -/
namespace Talmud.TheMarshAndTheAlleyInTheOwnershipDispute
open Catalog

def paragraph7 : List String := ["גמ׳", "אמאי", "יחלוקו", "וליחזי", "ברשות", "דמאן", "קיימא", "וליהוי", "אידך", "המוציא", "מחבירו", "עליו", "הראיה"]
def paragraph8 : List String := ["א\"ר", "חייא", "בר", "אבין", "אמר", "שמואל", "בעומדת", "באגם", "שפחה", "נמי", "דקיימא", "בסימטא"]
def paragraph9 : List String := ["ונוקמא", "אחזקת", "דמרא", "קמא", "וליהוי", "אידך", "המע\"ה"]
def paragraph10 : List String := ["הא", "מני", "סומכוס", "היא", "דאמר", "ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10
abbrev voices := [«rav-hiyya-b-avin»,«shmuel-(amora)»,«sumkhos»]
abbrev possess (buyer seller : Bool) := buyer != seller
abbrev divide (buyer seller sumakhos : Bool) := !buyer && !seller && sumakhos

def inPassage (p : Person) : Bool :=
  if p = «rav-hiyya-b-avin» then decide ((words.drop 14).take 3 = ["חייא", "בר", "אבין"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 18).take 1 = ["שמואל"]) else
  if p = «sumkhos» then decide ((words.drop 34).take 1 = ["סומכוס"]) else
  false

theorem textualCase  :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 3).take 4 = ["וליחזי", "ברשות", "דמאן", "קיימא"] ∧
     (words.drop 14).take 11 = ["חייא", "בר", "אבין", "אמר", "שמואל", "בעומדת", "באגם", "שפחה", "נמי", "דקיימא", "בסימטא"]) ∧
    (voices.Nodup ∧ possess false false = false ∧ possess true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b s : Bool) :
    (inPassage «rav-hiyya-b-avin» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 25).take 4 = ["ונוקמא", "אחזקת", "דמרא", "קמא"] ∧
     (words.drop 34).take 9 = ["סומכוס", "היא", "דאמר", "ממון", "המוטל", "בספק", "חולקין", "בלא", "שבועה"]) ∧
    (divide b s true ≠ divide b s false ↔ b = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.TheMarshAndTheAlleyInTheOwnershipDispute
