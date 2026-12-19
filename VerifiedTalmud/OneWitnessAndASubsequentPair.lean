import VerifiedTalmud.Catalog
/-! 74b:16. The double payment for proven theft stands separately. For the additional fine in the case of slaughter or sale, one witness begins below the bar but can join a later one. The comparison in 74b:17 allows later witnesses to suffice after admission. Rav Huna reports Rav as treating admission as a bar. A confession is never counted as a witness. -/
namespace Talmud.OneWitnessAndASubsequentPair
open Catalog

def words : List String := ["גמ׳", "על", "פי", "עד", "אחד", "פשיטא"]

def context74bp18 : List String := ["לאפוקי", "מדרב", "הונא", "אמר", "רב", "דאמר", "רב", "הונא", "אמר", "רב", "מודה", "בקנס", "ואח\"כ", "באו", "עדים", "פטור:"]
def context74bp13 : List String := ["מתני׳", "גנב", "ע\"פ", "שנים", "וטבח", "ומכר", "ע\"פ", "עד", "אחד", "או", "ע\"פ", "עצמו", "משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ד'", "וה'"]
def context74bp17 : List String := ["אמרי", "הא", "קמ\"ל", "ע\"פ", "עצמו", "דומיא", "דע\"פ", "עד", "אחד", "מה", "ע\"פ", "[עד]", "אחד", "כי", "אתי", "עד", "אחד", "מצטרף", "בהדיה", "מיחייב", "ע\"פ", "עצמו", "נמי", "כי", "אתו", "עדים", "מיחייב"]
def proved (n : Nat) := 2 ≤ n
def additional (admitted bars laterPair : Bool) := laterPair && !(admitted && bars)
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context74bp18.drop 6).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((context74bp18.drop 3).take 3 = ["אמר", "רב", "דאמר"]) else
  false

theorem textualCase (n : Nat) :
    ((words.drop 1).take 5 = ["על", "פי", "עד", "אחד", "פשיטא"]) ∧
    (((context74bp13.drop 12).take 8 = ["משלם", "תשלומי", "כפל", "ואינו", "משלם", "תשלומי", "ד'", "וה'"] ∧ (context74bp17.drop 13).take 7 = ["כי", "אתי", "עד", "אחד", "מצטרף", "בהדיה", "מיחייב"]) ∧ (¬ proved 1 ∧ (proved (1+n) ↔ 0 < n))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold proved
  omega

theorem consequence (adm pair : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["על", "פי", "עד", "אחד", "פשיטא"]) ∧
    (((context74bp18.drop 10).take 6 = ["מודה", "בקנס", "ואח\"כ", "באו", "עדים", "פטור:"]) ∧ (additional adm true pair ≠ additional adm false pair ↔ adm = true ∧ pair = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases adm <;> cases pair <;> decide

end Talmud.OneWitnessAndASubsequentPair
