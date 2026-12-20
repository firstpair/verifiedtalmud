import VerifiedTalmud.Catalog
/-! 68b:18, 68b:21. In the western report Rav and Rabbi Yoḥanan dispute birth for individual limbs. Compare two explanations of Rav’s prohibition. Leaving the boundary affects the actual portion. A majority taken as birth adds exactly a positive minority still inside. Use two disjoint portions of equal size in a total of three such units. Each alone is short and the cumulative total exceeds half. The attempted proof from the rule on the next page receives another reading under Rabbi Shimon, so the example distinguishes criteria without deciding which governs. -/
namespace Talmud.TheMinorityStillWithin
open Catalog

def paragraph18 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "למיסר", "מיעוט", "אבר", "שבפנים"]
def paragraph21 : List String := ["תא", "שמע"]
def context68bp17 : List String := ["במערבא", "מתנו", "הכי", "רב", "אמר", "יש", "לידה", "לאברים", "ורבי", "יוחנן", "אמר", "אין", "לידה", "לאברים"]
def context69ap2 : List String := ["לא", "לאתויי", "קלוט", "במעי", "פרה", "ואליבא", "דרבי", "שמעון", "דאע\"ג", "דאמר", "רבי", "שמעון", "קלוט", "בן", "פרה", "אסור", "הני", "מילי", "היכא", "דיצא", "לאויר", "העולם", "אבל", "במעי", "אמו", "שרי"]
def context68bp19 : List String := ["איבעיא", "להו", "לדברי", "האומר", "אין", "לידה", "לאברים", "הוציא", "העובר", "את", "ידו", "והחזירה", "וחזר", "והוציא", "את", "ידו", "והחזירה", "עד", "שהשלימו", "לרובו", "מהו", "מי", "אמרינן", "הא", "נפק", "ליה", "רובא", "או", "דלמא", "כיון", "דהדר", "הדר"]
def context68bp20 : List String := ["אם", "תמצי", "לומר", "כיון", "דהדר", "הדר", "הוציא", "עובר", "את", "ידו", "וחתכה", "וחזר", "והוציא", "את", "ידו", "וחתכה", "עד", "שהשלימו", "לרובו", "מהו", "מי", "אמרינן", "הא", "נפיק", "ליה", "רובא", "או", "דלמא", "רובא", "בבת", "אחת", "בעינן"]
def context69ap1 : List String := ["זה", "הכלל", "דבר", "שגופה", "אסור", "ושאינה", "גופה", "מותר", "שאין", "גופה", "לאתויי", "מאי", "לאו", "לאתויי", "כה\"ג"]
def words : List String := paragraph18 ++ paragraph21

def scope (outer inner : Nat) (birth : Bool) := if birth && decide (inner < outer) then outer + inner else outer
def together (a b total : Nat) := 2*a > total ∨ 2*b > total

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context68bp17.drop 3).take 2 = ["רב", "אמר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context68bp17.drop 8).take 2 = ["ורבי", "יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((context69ap2.drop 10).take 2 = ["רבי", "שמעון"]) else
  false

theorem difference (outer inner : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 4).take 4 = ["למיסר", "מיעוט", "אבר", "שבפנים"]) ∧
    (scope outer inner true ≠ scope outer inner false ↔ 0 < inner ∧ inner < outer) := by
  refine ⟨by decide, ?_⟩
  simp [scope]
  omega

theorem successive (u : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context68bp19.drop 17).take 3 = ["עד", "שהשלימו", "לרובו"] ∧
     (context68bp20.drop 28).take 4 = ["רובא", "בבת", "אחת", "בעינן"] ∧
     (context69ap1.drop 2).take 6 = ["דבר", "שגופה", "אסור", "ושאינה", "גופה", "מותר"] ∧
     (words.drop 8).take 2 = ["תא", "שמע"]) ∧
    (0 < u → (2 * (u + u) > 3 * u ∧ ¬together u u (3*u))) := by
  refine ⟨by decide, ?_⟩
  unfold together
  omega

end Talmud.TheMinorityStillWithin
