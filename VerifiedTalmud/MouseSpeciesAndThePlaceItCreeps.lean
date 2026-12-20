import VerifiedTalmud.Catalog
/-! 126b:18, 126b:19, 126b:20. Use two tests, the shared designation and the terrestrial species. The latter can only narrow the former. It drops the namesake from the sea. Copying only the name includes both kinds. The phrase about the earth discriminates between them on the reading about species. The continuation allows every place where it creeps. Release the restriction on location while keeping the species fixed. The two readings differ exactly for the terrestrial kind away from shore. -/
namespace Talmud.MouseSpeciesAndThePlaceItCreeps
open Catalog

def paragraph18 : List String := ["ת\"ר", "מתוך", "שנאמר", "עכבר", "שומע", "אני", "אפילו", "עכבר", "שבים", "ששמו", "עכבר", "ודין", "הוא", "טימא", "בחולדה", "וטימא", "בעכבר", "מה", "חולדה", "מין", "הגדל", "על", "הארץ", "אף", "עכבר", "מין", "הגדל", "על", "הארץ"]
def paragraph19 : List String := ["או", "כלך", "לדרך", "זו", "טימא", "בחולדה", "וטימא", "בעכבר", "מה", "חולדה", "כל", "ששמה", "חולדה", "אף", "עכבר", "כל", "ששמו", "עכבר", "אפי'", "עכבר", "שבים", "ששמו", "עכבר", "ת\"ל", "(ויקרא", "יא,", "ב)", "על", "הארץ"]
def paragraph20 : List String := ["אי", "על", "הארץ", "יכול", "על", "הארץ", "יטמא", "ירד", "לים", "לא", "יטמא"]
def context127ap1 : List String := ["ת\"ל", "(ויקרא", "יא,", "כט)", "השורץ", "כל", "מקום", "ששורץ"]
def words : List String := paragraph18 ++ paragraph19 ++ paragraph20

def byName (mouseName : Bool) := mouseName
def byKind (mouseName landKind : Bool) := mouseName && landKind
def atPlace (limit landKind ashore : Bool) := landKind && (!limit || ashore)

theorem weasel (n k : Bool) :
    ((words.drop 17).take 12 = ["מה", "חולדה", "מין", "הגדל", "על", "הארץ", "אף", "עכבר", "מין", "הגדל", "על", "הארץ"]) ∧
    ((byKind n k = true → byName n = true) ∧ (byName n ≠ byKind n k ↔ n = true ∧ k = false)) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases k <;> decide

theorem alternative (k : Bool) :
    ((words.drop 37).take 10 = ["מה", "חולדה", "כל", "ששמה", "חולדה", "אף", "עכבר", "כל", "ששמו", "עכבר"] ∧
     (words.drop 52).take 6 = ["ת\"ל", "(ויקרא", "יא,", "ב)", "על", "הארץ"]) ∧
    ((byKind true k = byName true ↔ k = true) ∧ byName true = byKind true true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem location (k s : Bool) :
    ((context127ap1.drop 5).take 3 = ["כל", "מקום", "ששורץ"] ∧
     (words.drop 62).take 7 = ["על", "הארץ", "יטמא", "ירד", "לים", "לא", "יטמא"]) ∧
    (atPlace false k s = k ∧ (atPlace true k s ≠ atPlace false k s ↔ k = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases s <;> decide

end Talmud.MouseSpeciesAndThePlaceItCreeps
