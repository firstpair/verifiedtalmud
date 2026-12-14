import VerifiedTalmud.Catalog
/-! 25b:6–7. Side 1 is the right and 2 the left. View 1 is the first opinion; view 2 is that of Rabbi Yishmael son of Rabbi Yoḥanan ben Beroka, who distinguishes a sword from a staff. His father is named only as a patronymic. The Jew is to be higher and is not to bend down before him. -/
namespace Talmud.WalkingBesideAnArmedGentile
open Catalog

def paragraph6 : List String := ["לא", "יתייחד", "אדם", "עמהן:", "ת\"ר", "ישראל", "שנזדמן", "לו", "עובד", "כוכבים", "בדרך", "טופלו", "לימינו", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקה", "אומר", "בסייף", "טופלו", "לימינו", "במקל", "טופלו", "לשמאלו"]
def paragraph7 : List String := ["היו", "עולין", "במעלה", "או", "יורדין", "בירידה", "לא", "יהא", "ישראל", "למטה", "ועובד", "כוכבים", "למעלה", "אלא", "ישראל", "למעלה", "ועובד", "כוכבים", "למטה", "ואל", "ישוח", "לפניו", "שמא", "ירוץ", "את", "גולגלתו"]

def words : List String := paragraph6 ++ paragraph7
abbrev keepsHimOn (view : Nat) (sword : Bool) : Nat := if view = 1 then 1 else if sword then 1 else 2
abbrev allowed (jewAbove bendsBeforeHim : Bool) := jewAbove && !bendsBeforeHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 14).take 3 = ["ישמעאל", "בנו", "של"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 22).take 6 = ["בסייף", "טופלו", "לימינו", "במקל", "טופלו", "לשמאלו"]) ∧
    (keepsHimOn 1 s = 1 ∧ keepsHimOn 2 true = 1 ∧ keepsHimOn 2 false = 2) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 41).take 13 = ["אלא", "ישראל", "למעלה", "ועובד", "כוכבים", "למטה", "ואל", "ישוח", "לפניו", "שמא", "ירוץ", "את", "גולגלתו"]) ∧
    (allowed a b = true ↔ (a = true ∧ b = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.WalkingBesideAnArmedGentile
