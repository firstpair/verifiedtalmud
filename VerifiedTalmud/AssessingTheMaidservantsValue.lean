import VerifiedTalmud.Catalog
/-! 40b:7–8. Shmuel’s father: one estimates what a person would pay for a virgin maidservant versus a non-virgin. The flag marks the purpose finally given, marrying her to his slave. For service virginity makes no difference, so the comparison is for marrying her to a slave in whom his master takes pleasure. The flags mark service and marriage to the slave. -/
namespace Talmud.AssessingTheMaidservantsValue
open Catalog

def paragraph7 : List String := ["פגם", "רואין", "אותה", "כאילו", "היא", "שפחה", "נמכרת:", "היכי", "שיימינן", "לה", "אמר", "אבוה", "דשמואל", "אומדין", "כמה", "אדם", "רוצה", "ליתן", "בין", "שפחה", "בתולה", "לשפחה", "בעולה", "לשמשו"]
def paragraph8 : List String := ["שפחה", "בעולה", "לשמשו", "מאי", "נפקא", "ליה", "מינה", "אלא", "בין", "שפחה", "בעולה", "לשפחה", "שאינה", "בעולה", "להשיאה", "לעבדו", "ולעבדו", "מאי", "נפקא", "ליה", "מינה", "בעבד", "שיש", "לו", "לרבו", "קורת", "רוח", "הימנו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev assessedBy (p : Person) (forHisSlave : Bool) : Bool := decide (p = «avuha-di-shmuel») && forHisSlave
abbrev matters (toServe toMarryToSlave : Bool) : Bool := !toServe && toMarryToSlave

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 11).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 7).take 11 = ["היכי", "שיימינן", "לה", "אמר", "אבוה", "דשמואל", "אומדין", "כמה", "אדם", "רוצה", "ליתן"]) ∧
    (assessedBy «avuha-di-shmuel» s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (m : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 32).take 8 = ["בין", "שפחה", "בעולה", "לשפחה", "שאינה", "בעולה", "להשיאה", "לעבדו"]) ∧
    (matters true m = false ∧ matters false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AssessingTheMaidservantsValue
