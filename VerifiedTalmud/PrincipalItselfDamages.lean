import VerifiedTalmud.Catalog
/-! 30b:14–15. The first flag marks that the principal itself does the damage, the second selects Rabbi Meir’s view on a document with interest. When the principal itself damages, it is forfeited on either view; otherwise only on Rabbi Meir’s. The first flag marks a prohibition already violated when the document was written, the second that damage is certain. With interest the sin was done at writing; with straw no one knows it will damage, so there is no penalty. -/
namespace Talmud.PrincipalItselfDamages
open Catalog

def paragraph14 : List String := ["אמר", "לך", "רב", "אנא", "דאמרי", "אפי'", "לרבנן", "עד", "כאן", "לא", "קאמרי", "רבנן", "התם", "אלא", "קרן", "דבהתירא", "אבל", "הכא", "קרן", "גופא", "קמזיק"]
def paragraph15 : List String := ["וזעירי", "אמר", "לך", "אנא", "דאמרי", "אפי'", "לר\"מ", "עד", "כאן", "לא", "קאמר", "ר\"מ", "התם", "אלא", "דמשעת", "כתיבה", "דעבד", "ליה", "שומא", "אבל", "הכא", "מי", "יימר", "דמזיק"]

def words : List String := paragraph14 ++ paragraph15
abbrev forfeits (principalDamages meirView : Bool) : Bool := principalDamages || meirView
abbrev penalized (violatedAtWriting damageCertain : Bool) : Bool := violatedAtWriting || damageCertain

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["אמר", "לך", "רב", "אנא"]) else
  if p = «zeiri» then decide ((words.drop 21).take 3 = ["וזעירי", "אמר", "לך"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 16).take 5 = ["אבל", "הכא", "קרן", "גופא", "קמזיק"]) ∧
    (forfeits true m = true ∧ forfeits false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v d : Bool) :
    (inPassage «rav» = true ∧
     inPassage «zeiri» = true ∧
     (words.drop 40).take 5 = ["אבל", "הכא", "מי", "יימר", "דמזיק"]) ∧
    (penalized true d = true ∧ (penalized v d = false ↔ v = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases d <;> decide

end Talmud.PrincipalItselfDamages
