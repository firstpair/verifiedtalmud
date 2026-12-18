import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 52a:20–22. The flags mark Torah-level impurity and the stringency of idolatry. Old Torah-level impurity returns. The flag marks the stringency of idolatry. He asks whether rabbinic impurity returns; if not, it returns only if idolatry’s impurity is treated as Torah-level (left unresolved). -/
namespace Talmud.HamnunaOnOldImpurityOfIdols
open Catalog

def paragraph20 : List String := ["רב", "המנונא", "משום", "טומאה", "ישנה", "קמיבעיא", "ליה", "דתנן", "כלי", "מתכות", "פשוטיהן", "ומקבליהן", "טמאין", "נשתברו", "טהרו", "חזר", "ועשאן", "כלים", "יחזרו", "לטומאה", "ישנה"]
def paragraph21 : List String := ["והכי", "קמיבעיא", "ליה", "כי", "הדרא", "טומאה", "ה\"מ", "לטומאה", "דאורייתא", "אבל", "טומאה", "דרבנן", "לא", "או", "דלמא", "ל\"ש", "ותיבעי", "ליה", "שאר", "טומאות", "דרבנן"]
def paragraph22 : List String := ["חדא", "מגו", "חדא", "קמיבעיא", "ליה", "טומאה", "דרבנן", "מי", "הדרא", "או", "לא", "הדרא", "את\"ל", "לא", "הדרא", "טומאה", "דעבודת", "כוכבים", "משום", "חומרא", "דעבודת", "כוכבים", "מי", "שויוה", "רבנן", "כטומאה", "דאורייתא", "או", "לא", "תיקו"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev returns (torahLevel idolatryStringent : Bool) : Bool := torahLevel || idolatryStringent


def participant (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((paragraph20.drop 0).take 2 = ["רב", "המנונא"]) else
  false

theorem textualCase (i : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (((words.drop 18).take 3 = ["יחזרו", "לטומאה", "ישנה"]) ∧
    (returns true i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (i : Bool) :
    (participant «rav-hamnuna-unspecified-bavli» = true) ∧
    (((words.drop 24).take 10 = ["כי", "הדרא", "טומאה", "ה\"מ", "לטומאה", "דאורייתא", "אבל", "טומאה", "דרבנן", "לא"]) ∧
    (returns false i = i)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.HamnunaOnOldImpurityOfIdols
