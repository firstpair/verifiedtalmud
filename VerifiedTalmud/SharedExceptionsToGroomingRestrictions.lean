import VerifiedTalmud.Catalog
/-! 13b:15. Group return from abroad, release from captivity or prison, and the stated lifting of a personal restriction. Each is sufficient under both lists, even without an independent purification case. Outside the shared categories compare a nazirite, the specified leper and the broader purification clause. Assume a leper here is entering purity. Model only these grounds, ignoring special kinds of cloth. -/
namespace Talmud.SharedExceptionsToGroomingRestrictions
open Catalog

def words : List String := ["מתני׳", "ואלו", "מגלחין", "במועד", "הבא", "ממדינת", "הים", "ומבית", "השביה", "והיוצא", "מבית", "האסורין", "והמנודה", "שהתירו", "לו", "חכמים", "וכן", "מי", "שנשאל", "לחכם", "והותר", "והנזיר", "והמצורע", "מטומאתו", "לטהרתו"]
def context13bp16 : List String := ["ואלו", "מכבסין", "במועד", "הבא", "ממדינת", "הים", "ומבית", "השביה", "והיוצא", "מבית", "האסורין"]
def context14ap1 : List String := ["ומנודה", "שהתירו", "לו", "חכמים", "וכן", "מי", "שנשאל", "לחכם", "והותר"]
def context14ap2 : List String := ["מטפחות", "הידים", "ומטפחות", "הספרים", "ומטפחות", "הספג", "הזבין", "והזבות", "והנדות", "והיולדות", "וכל", "העולין", "מטומאה", "לטהרה", "הרי", "אלו", "מותרין", "ושאר", "כל", "אדם", "אסורין:"]


def common (returned freed released : Bool) := returned || freed || released
def hair (commonCase nazir purifiedLeper : Bool) := commonCase || nazir || purifiedLeper
def wash (commonCase purified : Bool) := commonCase || purified

theorem released (r f l : Bool) :
    ((context13bp16.drop 3).take 8 = ["הבא", "ממדינת", "הים", "ומבית", "השביה", "והיוצא", "מבית", "האסורין"] ∧
     (context14ap1.drop 6).take 3 = ["שנשאל", "לחכם", "והותר"] ∧
     (words.drop 4).take 8 = ["הבא", "ממדינת", "הים", "ומבית", "השביה", "והיוצא", "מבית", "האסורין"] ∧
     (words.drop 16).take 5 = ["וכן", "מי", "שנשאל", "לחכם", "והותר"]) ∧
    (hair (common r f l) false false = wash (common r f l) false ∧ (wash (common r f l) false = false ↔ r = false ∧ f = false ∧ l = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases f <;> cases l <;> decide

theorem distinctLists (l p n : Bool) :
    ((context14ap2.drop 10).take 4 = ["וכל", "העולין", "מטומאה", "לטהרה"] ∧
     (words.drop 21).take 4 = ["והנזיר", "והמצורע", "מטומאתו", "לטהרתו"]) ∧
    (l = true → p = true → hair false n l = wash false p ∧ hair false true false ≠ wash false false ∧ hair false false false ≠ wash false true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases p <;> cases n <;> decide

end Talmud.SharedExceptionsToGroomingRestrictions
