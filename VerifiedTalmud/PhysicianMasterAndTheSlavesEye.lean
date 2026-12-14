import VerifiedTalmud.Catalog
/-! 24b:15–16. The first Tanna frees him; Rabban Shimon ben Gamliel requires intent to destroy. The first flag marks his view, the second intent. Rashbag of this baraita is taken as Rabban Shimon ben Gamliel of Usha. “And destroys it” requires intent to destroy that eye; the flags mark intent and its object. The Tanna, written ר״א, is not named. -/
namespace Talmud.PhysicianMasterAndTheSlavesEye
open Catalog

def paragraph15 : List String := ["תנו", "רבנן", "הרי", "שהיה", "רבו", "רופא", "ואמר", "לו", "לכחול", "לו", "עינו", "וסמאה", "לחתור", "לו", "שינו", "והפילה", "שיחק", "באדון", "ויצא", "לחירות", "רשב\"ג", "אומר", "(שמות", "כא,", "כו)", "ושחתה", "עד", "שיתכוין", "לשחתה"]
def paragraph16 : List String := ["ורבנן", "האי", "ושחתה", "מאי", "עבדי", "ליה", "מיבעי", "להו", "לכדתניא", "ר\"א", "אומר", "הרי", "שהושיט", "ידו", "למעי", "שפחתו", "וסימא", "עובר", "שבמעיה", "פטור", "מ\"ט", "דאמר", "קרא", "ושחתה", "עד", "שיכוין", "לשחתה"]

def words : List String := paragraph15 ++ paragraph16
abbrev freed (rsgView intended : Bool) := !rsgView || intended
abbrev liableForBlinding (intended reached : Bool) := intended && reached

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 20).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 4 = ["שיחק", "באדון", "ויצא", "לחירות"]) ∧
    (freed false i = true ∧ freed true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 48).take 8 = ["פטור", "מ\"ט", "דאמר", "קרא", "ושחתה", "עד", "שיכוין", "לשחתה"]) ∧
    (liableForBlinding false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PhysicianMasterAndTheSlavesEye
