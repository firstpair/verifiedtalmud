import VerifiedTalmud.Catalog
import VerifiedTalmud.AComparisonAfterAComparison
/-! 60b:9, 60b:10, 60b:11, 60b:12. Use Ravina’s case for Rabbi Yishmael. The blood was applied before destruction and meat remains. Requiring the altar when eating imposes a further test beyond earlier application. Reuse the earlier two-link model. Taking the recipient to be nonsacrificial removes the restriction on the second step when the recipient controls. Use two independent status flags. The present contrast is a sacred source and ordinary produce as recipient. Treat blood and meat as one original subject. The transfer to tithe can then be direct. A direct route remains available when a second juxtaposition would be barred. -/
namespace Talmud.BloodMeatAndSecondTithe
open Catalog

def paragraph9 : List String := ["ואיתקש", "בשרו", "לדמו", "מה", "דמו", "במזבח", "אף", "בשרו", "במזבח", "ואתי", "מעשר", "ויליף", "מבכור"]
def paragraph10 : List String := ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש", "מעשר", "דגן", "חולין", "הוא"]
def paragraph11 : List String := ["הניחא", "למ\"ד", "בתר", "למד", "אזלינן", "אלא", "למ\"ד", "בתר", "מלמד", "אזלינן", "מאי", "איכא", "למימר"]
def paragraph12 : List String := ["דם", "ובשר", "חדא", "מילתא", "היא"]
def context60bp1 : List String := ["ג'", "זקנים", "וזה", "אחד", "מהן", "רבי", "ישמעאל", "אומר", "יכול", "יעלה", "אדם", "מעשר", "שני", "לירושלים", "ויאכלנו", "בזמן", "הזה", "ודין", "הוא", "בכור", "טעון", "הבאת", "מקום", "ומעשר", "טעון", "הבאת", "מקום", "מה", "בכור", "אינו", "אלא", "בפני", "הבית", "אף", "מעשר", "אינו", "אלא", "בפני", "הבית"]
def context60bp8 : List String := ["אמר", "רבינא", "לעולם", "קסבר", "לא", "קידשה", "והכא", "במאי", "עסקינן", "בבכור", "שנזרק", "דמו", "קודם", "חורבן", "הבית", "וחרב", "הבית", "ועדיין", "בשרו", "קיים"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12

open AComparisonAfterAComparison
def eatFirstborn (bloodEarlier altarNow : Bool) := bloodEarlier && altarNow
def restricted (bySource sourceSacred targetSacred : Bool) :=
  if bySource then sourceSacred else targetSacred

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context60bp1.drop 5).take 2 = ["רבי", "ישמעאל"]) else
  if p = «ravina-(i)» then decide ((context60bp8.drop 1).take 1 = ["רבינא"]) else
  false

theorem altarStillRequired (b a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (context60bp8.drop 10).take 5 = ["שנזרק", "דמו", "קודם", "חורבן", "הבית"] ∧
     (words.drop 3).take 6 = ["מה", "דמו", "במזבח", "אף", "בשרו", "במזבח"]) ∧
    (eatFirstborn b a ≠ b ↔ b = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases a <;> decide

theorem ordinaryProduce (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 7 = ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"] ∧
     (words.drop 20).take 4 = ["מעשר", "דגן", "חולין", "הוא"]) ∧
    (reaches a b false (!restricted false true false) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem sourceOrTarget (s t : Bool) :
    ((words.drop 26).take 3 = ["בתר", "למד", "אזלינן"] ∧
     (words.drop 31).take 3 = ["בתר", "מלמד", "אזלינן"]) ∧
    (restricted true s t ≠ restricted false s t ↔ s ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem oneMatter (a b direct : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 37).take 5 = ["דם", "ובשר", "חדא", "מילתא", "היא"]) ∧
    (reaches a b direct false = true ↔ direct = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases direct <;> decide

end Talmud.BloodMeatAndSecondTithe
