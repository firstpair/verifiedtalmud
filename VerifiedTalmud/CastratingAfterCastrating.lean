import VerifiedTalmud.Catalog
/-! 33b:15–16. The flags mark that one leavens the offering and that another has already leavened it. Rabbi Ḥiyya bar Abba, citing Rabbi Yoḥanan, reports that all agree he is liable, so the second flag makes no difference. The verse lists bruised, crushed, detached and cut, one each: four kinds. Because one liable for cutting is surely liable for detaching, the extra term teaches liability for detaching after cutting. -/
namespace Talmud.CastratingAfterCastrating
open Catalog

def paragraph15 : List String := ["ועוד", "הכא", "בקראי", "פליגי", "והכא", "בקראי", "פליגי", "דאמר", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "הכל", "מודים", "במחמץ", "אחר", "מחמץ", "שהוא", "חייב", "דכתיב", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "ולא", "תעשה"]
def paragraph16 : List String := ["במסרס", "אחר", "מסרס", "שהוא", "חייב", "דכתיב", "(ויקרא", "כב,", "כד)", "ומעוך", "וכתות", "ונתוק", "וכרות", "אם", "על", "כורת", "חייב", "על", "נותק", "לא", "כל", "שכן", "אלא", "להביא", "נותק", "אחר", "כורת", "שהוא", "חייב"]

def words : List String := paragraph15 ++ paragraph16
abbrev liableAfterAnother (leavens alreadyLeavened : Bool) : Bool := leavens
abbrev castrationKinds (bruised crushed detached cut : Nat) : Nat := bruised + crushed + detached + cut

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 9).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 7 = ["הכל", "מודים", "במחמץ", "אחר", "מחמץ", "שהוא", "חייב"]) ∧
    (liableAfterAnother l a = liableAfterAnother l false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 39).take 4 = ["ומעוך", "וכתות", "ונתוק", "וכרות"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → castrationKinds a b c d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold castrationKinds
  omega

end Talmud.CastratingAfterCastrating
