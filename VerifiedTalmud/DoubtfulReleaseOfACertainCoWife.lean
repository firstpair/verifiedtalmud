import VerifiedTalmud.Catalog
/-! 19b:11. In the clarification of Rabbi Shimon’s clause, test discharge under both possible readings of the second brother’s betrothal. One sufficient route and one insufficient route leave a certain obligation standing. Take the two possible statuses as exhaustive. Release of the definitely bound co-wife must work in both. Exchanging their order cannot affect that conclusion. -/
namespace Talmud.DoubtfulReleaseOfACertainCoWife
open Catalog

def words : List String := ["חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרה", "מ\"ט", "משום", "דהואי", "צרה", "ודאי", "ובעלת", "מאמר", "ספק", "ואין", "ספק", "מוציא", "מידי", "ודאי"]

def context19bp1 : List String := ["ר'", "שמעון", "אומר", "ביאתה", "או", "חליצתה", "של", "אחת", "מהם", "פוטרת", "צרתה", "חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרה", "כנסה", "ומת", "ואח\"כ", "נולד", "לו", "אח", "או", "שנולד", "לו", "אח", "ואח\"כ", "כנסה", "ומת", "שתיהן", "פטורות", "מן", "החליצה", "ומן", "הייבום"]
def releases (routeA routeB : Bool) := routeA && routeB
def remains (certain routeA routeB : Bool) := certain && !releases routeA routeB
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context19bp1.drop 0).take 2 = ["ר'", "שמעון"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 6 = ["חלץ", "לבעלת", "מאמר", "לא", "נפטרה", "צרה"] ∧
     (words.drop 9).take 5 = ["צרה", "ודאי", "ובעלת", "מאמר", "ספק"]) ∧
    (((context19bp1.drop 3).take 8 = ["ביאתה", "או", "חליצתה", "של", "אחת", "מהם", "פוטרת", "צרתה"]) ∧ (remains true true b = true ↔ b = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 5 = ["ואין", "ספק", "מוציא", "מידי", "ודאי"]) ∧
    (((context19bp1.drop 3).take 8 = ["ביאתה", "או", "חליצתה", "של", "אחת", "מהם", "פוטרת", "צרתה"]) ∧ (remains true a b = remains true b a ∧ (remains true a b = false ↔ a = true ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.DoubtfulReleaseOfACertainCoWife
