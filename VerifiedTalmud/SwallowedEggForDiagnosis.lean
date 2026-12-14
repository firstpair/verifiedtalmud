import VerifiedTalmud.Catalog
/-! 50b:6–7. A thousand times in hot water and a thousand in cold, two thousand in all. The flags mark swallowing the test object and an internal wound. The wound shows only if the object was swallowed and a wound is there, as with the stalk with which Shmuel tested himself. -/
namespace Talmud.SwallowedEggForDiagnosis
open Catalog

def paragraph6 : List String := ["ומותר", "בביצה", "טורמיטא:", "מאי", "ביצה", "טורמיטא", "אמר", "שמואל", "עבדא", "דעביד", "לה", "שוי", "אלפא", "דינרי", "ומעייל", "לה", "אלפא", "זימני", "במיא", "חמימי", "ואלפא", "זימני", "במיא", "קרירי", "עד", "דמתזוטרא", "כי", "היכי", "דבלעיתה", "ואם", "אית", "כיבא", "סריך", "עלה", "וכד", "נפקא", "ואתיא", "ידע", "אסיא", "מאי", "סמא", "מתבעי", "ליה", "ובמאי", "מתי"]
def paragraph7 : List String := ["שמואל", "הוה", "בדיק", "נפשיה", "בקולחא", "עד", "דמסתרין", "אינשי", "ביתיה", "עליה", "שעריהון"]

def words : List String := paragraph6 ++ paragraph7
abbrev immersions (hot cold : Nat) : Nat := hot + cold
abbrev detects (swallowed woundPresent : Bool) := swallowed && woundPresent

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase (h c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 20).take 4 = ["ואלפא", "זימני", "במיא", "קרירי"]) ∧
    (h = 1000 → c = 1000 → immersions h c = 2000) := by
  refine ⟨by decide, ?_⟩
  unfold immersions
  omega

theorem consequence (w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 45).take 5 = ["שמואל", "הוה", "בדיק", "נפשיה", "בקולחא"]) ∧
    (detects true w = w ∧ detects false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SwallowedEggForDiagnosis
