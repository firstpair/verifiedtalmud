import VerifiedTalmud.Catalog
/-! 34a:2–3. The flags mark treating one adjured like one who swears and treating the wilful like the inadvertent. Testimony has both and the deposit has neither. The scope here copies the scope there. Two source scopes give the same result exactly when they agree. -/
namespace Talmud.DepositAndTestimonyOaths
open Catalog

def paragraph2 : List String := ["מה", "לפקדון", "שכן", "לא", "עשה", "בו", "מושבע", "כנשבע", "ומזיד", "כשוגג", "תאמר", "בעדות", "שכן", "עשה", "בה", "מושבע", "כנשבע", "ומזיד", "כשוגג"]
def paragraph3 : List String := ["ת\"ל", "תחטא", "תחטא", "לגזירה", "שוה", "נאמר", "כאן", "(ויקרא", "ה,", "כא)", "תחטא", "ונאמר", "להלן", "תחטא", "מה", "להלן", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "אף", "כאן", "אינו", "מדבר", "אלא", "בתביעת", "ממון"]

def words : List String := paragraph2 ++ paragraph3
abbrev equated (adjured wilful : Bool) := adjured && wilful
abbrev here (there : Bool) := there

theorem textualCase (a w : Bool) :
    ((words.drop 6).take 4 = ["מושבע", "כנשבע", "ומזיד", "כשוגג"]) ∧
    (equated a w = true ↔ a = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 33).take 14 = ["מה", "להלן", "אינו", "מדבר", "אלא", "בתביעת", "ממון", "אף", "כאן", "אינו", "מדבר", "אלא", "בתביעת", "ממון"]) ∧
    (here a = here b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DepositAndTestimonyOaths
