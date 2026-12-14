import VerifiedTalmud.Catalog
/-! 104a:16–18. The first flag records that the animal was flayed before the defect was found. The expert’s permission is granted here. Rabbi Ḥiyya bar Abba reports the ruling. The second flag records that an expert had permitted the firstborn. -/
namespace Talmud.FirstbornHideAndTheExpert
open Catalog

def paragraph16 : List String := ["קסבר", "נמצאת", "טריפה", "בבני", "מעיים", "מרצה", "דיקא", "נמי", "דקתני", "א\"ר", "עקיבא", "מדבריו", "למדנו", "שהמפשיט", "את", "הבכור", "ונמצא", "טריפה", "שיאותו", "הכהנים", "בעורו", "ש\"מ"]
def paragraph17 : List String := ["ואלא", "מאי", "קמ\"ל", "ר\"ע", "הא", "קמ\"ל", "אפילו", "בגבולין"]
def paragraph18 : List String := ["א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הלכה", "כר\"ע", "ואף", "ר\"ע", "לא", "אמר", "אלא", "כשהתירו", "מומחה", "אבל", "לא", "התירו", "מומחה", "לא"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev priestsKeepHide (flayedBeforeFound expertPermitted : Bool) := flayedBeforeFound && expertPermitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 10).take 1 = ["עקיבא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 31).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 35).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 8 = ["שהמפשיט", "את", "הבכור", "ונמצא", "טריפה", "שיאותו", "הכהנים", "בעורו"]) ∧
    (priestsKeepHide f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 10 = ["לא", "אמר", "אלא", "כשהתירו", "מומחה", "אבל", "לא", "התירו", "מומחה", "לא"]) ∧
    (priestsKeepHide true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.FirstbornHideAndTheExpert
