import VerifiedTalmud.Catalog
/-! 27a:15–18. Rabbi Yoḥanan explains that the duty is to overturn the bed, whatever the mourner sleeps on. A true flag marks a teaching that only excludes the blessing. The inference is that incense is still brought, against the baraita just cited. -/
namespace Talmud.MournerBedAndIncense
open Catalog

def paragraph15 : List String := ["אמר", "רבי", "יעקב", "בר", "אחא", "אמר", "רבי", "יהושע", "בן", "לוי", "הלכה", "כרבן", "שמעון", "בן", "גמליאל", "(איתמר", "נמי)", "אמר", "רבי", "יעקב", "בר", "אחא", "אמר", "רבי", "אסי", "מטה", "שנקליטיה", "יוצאין", "זוקפה", "ודיו"]
def paragraph16 : List String := ["תנו", "רבנן", "ישן", "על", "גבי", "כסא", "על", "גבי", "אודייני", "גדולה", "על", "גבי", "קרקע", "לא", "יצא", "ידי", "חובתו", "אמר", "רבי", "יוחנן", "שלא", "קיים", "כפיית", "המטה"]
def paragraph17 : List String := ["תנו", "רבנן", "מכבדין", "ומרביצין", "בבית", "האבל", "ומדיחין", "קערות", "וכוסות", "וצלוחיות", "וקיתוניות", "בבית", "האבל", "ואין", "מביאין", "את", "המוגמר", "ואת", "הבשמים", "לבית", "האבל"]
def paragraph18 : List String := ["איני", "והא", "תני", "בר", "קפרא", "אין", "מברכין", "לא", "על", "המוגמר", "ולא", "על", "הבשמים", "בבית", "האבל", "ברוכי", "הוא", "דלא", "מברכין", "הא", "אתויי", "מייתי'"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18
abbrev fulfilled (overturned : Bool) := overturned
abbrev impliedBrought (notBlessed : Bool) := notBlessed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 2).take 3 = ["יעקב", "בר", "אחא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 7).take 3 = ["יהושע", "בן", "לוי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 49).take 1 = ["יוחנן"]) else
  if p = «bar-kappara» then decide ((words.drop 78).take 2 = ["בר", "קפרא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 50).take 4 = ["שלא", "קיים", "כפיית", "המטה"]) ∧
    (fulfilled o = false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 90).take 6 = ["ברוכי", "הוא", "דלא", "מברכין", "הא", "אתויי"]) ∧
    (impliedBrought n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MournerBedAndIncense
