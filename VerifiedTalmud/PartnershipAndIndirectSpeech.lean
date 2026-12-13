import VerifiedTalmud.Catalog
/-! 63b:8. Shmuel’s father describes a partnership that could lead to an obligation to swear and an invocation. Partnership by itself leaves both further conditions open. Only this particular route to indirect invocation is modeled. It can be completed for some oath and invocation exactly when a partnership is present. -/
namespace Talmud.PartnershipAndIndirectSpeech
open Catalog

def words : List String := ["ולא", "יגרום", "לאחרים", "שידרו", "בשמו", "ושיקיימו", "בשמו", "מסייעא", "ליה", "לאבוה", "דשמואל", "דאמר", "אבוה", "דשמואל", "אסור", "לאדם", "שיעשה", "שותפות", "עם", "העובד", "כוכבים", "שמא", "יתחייב", "לו", "שבועה", "ונשבע", "בעבודת", "כוכבים", "שלו", "והתורה", "אמרה", "לא", "ישמע", "על", "פיך"]

def chain (partners debt invokes : Bool) := partners && debt && invokes

def inPassage (p : Person) : Bool :=
  if p = «avuha-di-shmuel» then decide ((words.drop 12).take 2 = ["אבוה", "דשמואל"]) else
  false

theorem textualCase (d i : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 21).take 8 = ["שמא", "יתחייב", "לו", "שבועה", "ונשבע", "בעבודת", "כוכבים", "שלו"]) ∧
    (chain true d i = true ↔ d = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence (p : Bool) :
    (inPassage «avuha-di-shmuel» = true ∧
     (words.drop 0).take 7 = ["ולא", "יגרום", "לאחרים", "שידרו", "בשמו", "ושיקיימו", "בשמו"] ∧
     (words.drop 31).take 4 = ["לא", "ישמע", "על", "פיך"]) ∧
    ((∃ d i, chain p d i = true) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PartnershipAndIndirectSpeech
