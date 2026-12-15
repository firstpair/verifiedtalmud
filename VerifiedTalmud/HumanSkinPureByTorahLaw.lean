import VerifiedTalmud.Catalog
/-! 122a:13–15. The first flag marks impurity by Torah law, the second the rabbinic decree. Ulla says that by Torah law human skin is pure, and the Sages declared it impure lest a person make his parents’ skins into mats. The first flag marks the version that attaches Ulla’s statement to the latter clause, the second that the skin was tanned. On that version only tanned human skin is pure by Torah law and untanned skin is impure by Torah law; on the other version it is pure by Torah law in both cases. -/
namespace Talmud.HumanSkinPureByTorahLaw
open Catalog

def paragraph13 : List String := ["גמ׳", "אמר", "עולא", "דבר", "תורה", "עור", "אדם", "טהור", "ומה", "טעם", "אמרו", "טמא", "גזירה", "שמא", "יעשה", "אדם", "עורות", "אביו", "ואמו", "שטיחין"]
def paragraph14 : List String := ["ואיכא", "דמתני", "לה", "אסיפא", "וכולן", "שעיבדן", "או", "שהילך", "בהן", "כדי", "עבודה", "טהורין", "חוץ", "מעור", "אדם", "אמר", "עולא", "דבר", "תורה", "עור", "אדם", "שעבדו", "טהור", "ומה", "טעם", "אמרו", "טמא", "גזירה", "שמא", "יעשה", "אדם", "עורות", "אביו", "ואמו", "שטיחין"]
def paragraph15 : List String := ["מאן", "דמתני", "לה", "ארישא", "כ\"ש", "אסיפא", "ומאן", "דמתני", "אסיפא", "אבל", "ארישא", "טומאה", "דאורייתא:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev impureInPractice (byTorah decree : Bool) := byTorah || decree
abbrev impureByTorah (latterClauseVersion tanned : Bool) := latterClauseVersion && !tanned

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 3).take 9 = ["דבר", "תורה", "עור", "אדם", "טהור", "ומה", "טעם", "אמרו", "טמא"]) ∧
    (impureInPractice false true = true ∧ impureInPractice false false = false ∧ impureInPractice true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (t : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 61).take 7 = ["ומאן", "דמתני", "אסיפא", "אבל", "ארישא", "טומאה", "דאורייתא:"]) ∧
    (impureByTorah true false = true ∧ impureByTorah true true = false ∧ impureByTorah false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HumanSkinPureByTorahLaw
